import TaxLaw.ExciseModifiedRates

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open ElectronicExcise (Program)

inductive RevenueAct where
  | sales
  | excise (p : Program)
  deriving Repr, DecidableEq

structure AdjustmentRequest where
  due : Date
  paid : Date
  stateHolidays : List Date
  electronic : Bool
  prepayment : Bool
  deficiencyOrNoReturnDetermination : Bool
  jeopardyDetermination : Bool
  agencyFoundMonthlyInequitable : Bool
  adjustmentRequested : Bool
  reliefFromAllApplicablePenaltiesGranted : Bool
  principalCents : Nat
  observations : Observations
  deriving Repr, ToJson, FromJson
def businessDayFollowing (q : AdjustmentRequest) : Option Date := do
  guard (q.due.valid && q.stateHolidays.all Date.valid)
  TraderRights.businessAfter q.due 1 q.stateHolidays
def paymentIncluded (act : RevenueAct) (q : AdjustmentRequest) :=
  match act with
  | .sales => !q.deficiencyOrNoReturnDetermination && !q.jeopardyDetermination
  | .excise p => ElectronicExcise.covers p q.prepayment q.deficiencyOrNoReturnDetermination q.jeopardyDetermination
def oneBankDayLate (q : AdjustmentRequest) :=
  q.paid.valid && businessDayFollowing q == some q.paid
def useDailyInterest (act : RevenueAct) (q : AdjustmentRequest) :=
  paymentIncluded act q && q.electronic && q.agencyFoundMonthlyInequitable &&
    q.adjustmentRequested && q.reliefFromAllApplicablePenaltiesGranted && oneBankDayLate q
def adjustedInterestCents (act : RevenueAct) (q : AdjustmentRequest) : Option Nat := do
  guard (useDailyInterest act q)
  chargeInterest q.principalCents true true q.observations (California.Statute.plusDays 1 q.due) q.paid
theorem no_implicit_daily_reduction (act : RevenueAct) (q : AdjustmentRequest)
    (h : (adjustedInterestCents act q).isSome) :
    q.adjustmentRequested ∧ q.reliefFromAllApplicablePenaltiesGranted ∧ q.electronic ∧
      businessDayFollowing q = some q.paid := by
  by_cases ok : useDailyInterest act q
  · simp only [useDailyInterest,oneBankDayLate,Bool.and_eq_true,beq_iff_eq] at ok
    grind
  · simp [adjustedInterestCents,ok,guard] at h
    cases h

def dailyAdjustmentRows (src : String) (act : RevenueAct) (q : AdjustmentRequest) : Plan Effect :=
  let useDaily := useDailyInterest act q
  let interest := adjustedInterestCents act q
  let day := businessDayFollowing q
  let rate := modifiedAnnualRate true q.observations q.paid
  let facts := [
    [clause useDaily False (Effect.instruction "Instead of monthly interest charge simple daily interest from the due date to payment."),
     clause useDaily False (.days (civilDay q.paid - civilDay q.due)),
     clause interest.isSome False (.cents (interest.getD 0)),
     clause (useDaily && interest.isNone) False (.review "Obtain the annual rates for each calendar day charged.")],
    [clause (oneBankDayLate q) False (.instruction "Paid one business day late."),
     clause (day.isNone || !q.paid.valid) False (.review "Verify the due date, payment date and state holidays.")],
    directRow q.reliefFromAllApplicablePenaltiesGranted "All penalties applicable to this payment were relieved.",
    directRow q.adjustmentRequested "A request for this daily adjustment was filed."]
  let modified := [clause True False (Effect.instruction "Divide each §6591.5(a) annual rate by 365."),
                   clause (useDaily && rate.isSome) False (.rate (rate.getD 0) 365)]
  let business := [clause True False (Effect.instruction "Exclude weekends and designated state holidays."),
                   clause day.isSome False (.deadline (day.getD q.due))]
  let agency := directRow true "Department means the California Department of Tax and Fee Administration."
  let defs := match act with
    | .excise .timber => [directRow true "Apply the special definitions.", business, agency, modified]
    | .excise .hazard | .excise .phone => [modified,agency,business]
    | _ => [modified,business]
  let prepayment := paymentIncluded act {q with
    prepayment := true, deficiencyOrNoReturnDetermination := false, jeopardyDetermination := false}
  ⟨src,facts ++ defs ++ [
    directRow (!(paymentIncluded act {q with prepayment := false})) "Determination excluded from this adjustment.",
    directRow (!q.electronic || (q.prepayment && !prepayment)) "Outside this section's covered electronic payments."]⟩
def followingMonday : AdjustmentRequest :=
  ⟨⟨2025,7,18⟩,⟨2025,7,21⟩,[],true,false,false,true,true,true,true,365000,ordinaryObservations⟩
theorem daily_scope_and_weekend :
    adjustedInterestCents (.excise .phone) followingMonday = some 300 ∧
    adjustedInterestCents (.excise .tobacco) followingMonday = none ∧
    adjustedInterestCents .sales {followingMonday with jeopardyDetermination := false, prepayment := true} = some 300 ∧
    adjustedInterestCents (.excise .phone) {followingMonday with stateHolidays := [⟨2025,7,21⟩]} = none :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
