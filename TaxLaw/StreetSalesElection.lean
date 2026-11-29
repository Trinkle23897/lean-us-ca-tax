import TaxLaw.TwoMainStreetRounds
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Venue)
open California (Date)

inductive ReturnOrder where
 | firstMonthly | firstQuarter | firstOther | later
 deriving DecidableEq,Repr,ToJson,FromJson

structure StreetReturn where
  order : ReturnOrder
  due : Date
  filed : Date
  qualifiedTax : Nat
  separateRequiredPrepayments : Nat
  salesElectedAndReceived : Bool
  conversionAfterElectionContinuesOperations : Option Bool
  awardRemaining : Nat
  deriving Repr,ToJson,FromJson

def firstDue (second : Bool) := if second then 20220430 else 20210430
def lastDue (second : Bool) := if second then 20270430 else 20260430

def firstOrLater (second : Bool) (q : StreetReturn) :=
  let first := firstDue second
  match q.order with
  | .firstMonthly | .firstQuarter => q.due.stamp==first
  | .firstOther => decide (q.due.stamp≥first)
  | .later => decide (q.due.stamp>first)

def returnMatches (second : Bool) (x : StreetReturn) :=
   x.due.valid && x.filed.valid && x.salesElectedAndReceived && firstOrLater second x &&
   (x.conversionAfterElectionContinuesOperations.isNone ||
     (second && x.conversionAfterElectionContinuesOperations==some true)) &&
   (x.separateRequiredPrepayments==0 || (second && (x.order==.firstQuarter || x.order==.later)))

structure SalesCredit where
  dueCovered : Nat
  stillOpen : Nat
  forfeited : Nat
  cashRefund : Nat
  interest : Nat
  deriving Repr,ToJson,DecidableEq

def onSales (second : Bool) (x : StreetReturn) : Option SalesCredit :=
   if !returnMatches second x then none
   else if max x.due.stamp x.filed.stamp>lastDue second then
      if x.order==.later then some ⟨0,0,x.awardRemaining,0,0⟩ else none
   else
     let applied := min x.awardRemaining (x.qualifiedTax+x.separateRequiredPrepayments)
     some ⟨applied,x.awardRemaining-applied,0,0,0⟩

theorem two_cutoffs (second : Bool) (x : StreetReturn) (v : SalesCredit) :
   onSales second x=some v ↔ returnMatches second x ∧
    v.cashRefund=0 ∧ v.interest=0 ∧ v.dueCovered+v.stillOpen+v.forfeited=x.awardRemaining ∧
    ((x.due.stamp≤lastDue second ∧ x.filed.stamp≤lastDue second ∧
      v.dueCovered=min (x.qualifiedTax+x.separateRequiredPrepayments) x.awardRemaining ∧ v.forfeited=0) ∨
     (x.order=.later ∧ (x.due.stamp>lastDue second ∨ x.filed.stamp>lastDue second) ∧
      v.forfeited=x.awardRemaining)) := by
   cases v; simp [onSales];grind

def income2021 (x : SmallApplicant) : Option Incentives.Allowed :=
   (smallIncrease x).map (fun n => if x.ledger.venue==.income then Incentives.grant n (some 5) n
                else Incentives.grant 0 (some 5))

theorem no_shareholder_double_dip (x : SmallApplicant) (v : Incentives.Allowed) :
    income2021 x=some v ↔
     ∃ n, smallIncrease x=some n ∧
       ((x.ledger.venue=.income ∧ v=Incentives.grant n (some 5) n) ∨
        (x.ledger.venue≠.income ∧ v=Incentives.grant 0 (some 5))) := by
   cases h : smallIncrease x <;> simp [h,income2021];grind

structure StreetCorrection where
  stamp : Date
  electedSales : Bool
  permitSuspendedRevokedCanceledClosed : Bool
  daysWithoutRequestedRecords : Nat
  clericalOrApplicantReduction : Bool
  waitingInReceiptOrder : Bool
  deriving Repr,ToJson,FromJson

structure QueueDirections where
  mayChangeToIncome : Bool
  mustCancelOrReduce : Bool
  mayReduce : Bool
  offerAvailableAmountInQueue : Bool
  deriving Repr,ToJson,DecidableEq

def administration (x : StreetCorrection) : Option QueueDirections :=
  if !x.stamp.valid || x.stamp.stamp<20211101 then none
  else some ⟨x.electedSales && x.permitSuspendedRevokedCanceledClosed && x.stamp.stamp≤20220330,
     x.daysWithoutRequestedRecords>15,x.clericalOrApplicantReduction,
     x.waitingInReceiptOrder && x.stamp.stamp≥20211201 && x.stamp.stamp<20220401⟩

theorem revising_sales_choice (x : StreetCorrection) (v : QueueDirections) :
    administration x=some v ↔ x.stamp.valid ∧ x.stamp.stamp≥20211101 ∧
      (v.mayChangeToIncome ↔ x.electedSales ∧ x.permitSuspendedRevokedCanceledClosed ∧ x.stamp.stamp≤20220330) ∧
      (v.mustCancelOrReduce ↔ 16≤x.daysWithoutRequestedRecords) ∧
      v.mayReduce=x.clericalOrApplicantReduction ∧
      (v.offerAvailableAmountInQueue ↔ x.waitingInReceiptOrder ∧ x.stamp.stamp≥20211201 ∧ x.stamp.stamp<20220401) := by
   cases v; simp [administration];grind

def salesCarry (year : Nat) (late : Bool) : StreetReturn :=
   let due := Date.mk year 4 30
   ⟨.later,due,if late then ⟨year,5,1⟩ else due,4500,0,true,none,6000⟩
end TaxLaw.StateCreditLaw
