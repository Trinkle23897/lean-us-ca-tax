import TaxLaw.TimeGrantedToFile
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

inductive FilingDates where
 | documentTimes (year : Nat) (w2w3OrNonemployee electronicB otherStatutoryDeadline : Bool) (office : OfficeCalendar)
 | incomeTimes (q : IncomeYear)
 | transferCutoff (q : TransferDates)
 | extensionGranted (q : ExtendedFiling)
 | payAtFiling (required otherControllingRule : Bool) (ordinaryDue : Date)
     (election6014Effective : Bool) (demandMailed : Option Date) (office : OfficeCalendar)
 | firstBusinessDay (due performed : Date) (extended : Option Date) (office : OfficeCalendar)
 | californiaYearEnd (close : Date) (closed : List Date)
 | californiaExtension (q : StateTime)
 deriving Repr, ToJson, FromJson

def ordinaryBillDate (due : Date) (election : Bool) (demand : Option Date) (office : OfficeCalendar) :=
  (Returns.payBy due election demand).bind (fun d => realLastDay office d none)

def datesForReturns : FilingDates → Plan DeadlineEffect
 | .documentTimes y early electronic other office =>
    let last := (ReturnsData.deadline y early electronic).bind (fun d => realLastDay office d none)
    ⟨"US:6071",[
      [deadlineRule true (early || electronic || other) "Secretary must set the filing time by regulation."],
      [clause electronic early (.finalDay "Electronic subpart B filing, March 31" last)],
      [issueDate early "W-2, W-3 and nonemployee compensation, January 31" last],
      [deadlineRule true false "See §§4901 and 5732 for special taxes payable before trade."]]⟩
 | .incomeTimes q => ⟨"US:6072",incomeCalendar q⟩
 | .transferCutoff q => ⟨"US:6075",transferCalendar q⟩
 | .extensionGranted q => ⟨"US:6081",extensionCalendar q⟩
 | .payAtFiling required other original compute date office =>
    let ordinary := required && !other
    let last := ordinaryBillDate original compute date office
    ⟨"US:6151",[
      [deadlineRule required (other || compute)
          "Pay without assessment or demand to the officer at the return's unextended time and place."],
      [issueDate (ordinary && compute) "Thirty days after mailing notice and demand, subject to §1.6151-1(b)" last],
      [deadlineRule true false "Authority for payments to government depositaries under §6302(c)."],
      [issueDate ordinary "Last payment day determined without an extension to pay" last]]⟩
 | .firstBusinessDay stated performed extension office =>
    let last := realLastDay office stated extension
    ⟨"US:7503",[[
       issueDate true "First open day on or after authorized last day" last,
       clause (performed.valid ∧ last.any (fun d => performed.stamp≤d.stamp)) False .consideredTimely]]⟩
 | .californiaYearEnd d holidays =>
    sentence "18566" (issueDate d.valid "Unextended fifteenth day of fourth month"
      (Returns.following (Returns.fifteenth d 4) holidays))
 | .californiaExtension q => ⟨"18567",statePeriods q⟩

theorem w2_first (y : Nat) (online other : Bool) (c : OfficeCalendar) :
   claimAt (decidePlan (datesForReturns (.documentTimes y true online other c))) 2 0 =
      some (.enacted (.finalDay "W-2, W-3 and nonemployee compensation, January 31"
       (realLastDay c ⟨y+1,1,31⟩ none))) := rfl

theorem ordinary_payment_waits_for_no_notice (d : Date) (m : Option Date) (office : OfficeCalendar) :
    ordinaryBillDate d false m office = realLastDay office d none ∧
    ordinaryBillDate d true none office = none := ⟨rfl,rfl⟩

abbrev FilingDatesOutcome := Judgments DeadlineEffect
abbrev lastDayRule := readPlan datesForReturns

theorem lastDay_cases (k : String) (x : FilingDates) (v : FilingDatesOutcome) :
    resolve (lastDayRule k) x=some v ↔ permits (lastDayRule k) x v :=
  prescribed_effect (lastDayRule k) x v
end TaxLaw.CodeConstructionLaw
