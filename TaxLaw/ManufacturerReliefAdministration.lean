import TaxLaw.ManufacturerPurchaseLimit
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California

structure OldDeficiency where
 purchasedOrLeased : Date
 qualifiedPersonPropertyAndUsefulLife : Bool
 validRefundRequest : Option Date
 unpaidIncludingPenaltiesAndInterest : Nat
 paidOnDetermination : Nat
 deriving Repr,ToJson,FromJson

def deficiencyPeriod (x : OldDeficiency) :=
 x.purchasedOrLeased.valid && 20140701≤x.purchasedOrLeased.stamp &&
 x.purchasedOrLeased.stamp<20180101 && x.qualifiedPersonPropertyAndUsefulLife
def requestedByJune (x : OldDeficiency) :=
 x.validRefundRequest.any (fun d=>d.valid && d.stamp≥x.purchasedOrLeased.stamp && d.stamp≤20180630)
def deficiencyAdjustment (x : OldDeficiency) :=
 if deficiencyPeriod x then some (true,if requestedByJune x
    then (x.unpaidIncludingPenaltiesAndInterest,x.paidOnDetermination) else (0,0)) else none

theorem cancel_and_refund (x : OldDeficiency) (v : Bool × Nat × Nat) :
 deficiencyAdjustment x=some v ↔ deficiencyPeriod x ∧ v.1 ∧
    ((requestedByJune x ∧ v.2.1=x.unpaidIncludingPenaltiesAndInterest ∧ v.2.2=x.paidOnDetermination) ∨
     (¬requestedByJune x ∧ v.2=(0,0))) := by
 obtain ⟨a,b,c⟩ := v
 simp [deficiencyAdjustment];grind

/-- (g)(2)(B)(ii). Inputs are for persons already qualified. -/
def specialReport (industry2012 : Nat) (trade25128c1 : Bool) :=
 Retail.industry industry2012 && (!pre2018Industry industry2012 || trade25128c1)

theorem included_in_report (code : Nat) (special : Bool) :
 specialReport code special ↔
 (221111≤code ∧ code≤221118) ∨ code=221122 ∨ (pre2018Industry code ∧ special) := by
 simp [specialReport,Retail.industry,pre2018Industry];grind

structure TransfersDue where
 comparisonToLegislatureAndFinanceBy : Nat
 firstDayOfGeneralRevenueReport : Option Nat
 specialRevenueReportRequired : Bool
 mandatoryByJune30SubjectToConcurrence : Option Nat
 optionalJuly31Ceiling : Option Nat
 permissibleDiscretionaryTransfer : Option Nat
 deriving DecidableEq,Repr,ToJson

structure FiscalInputs where
 calendarYear : Nat
 specialReportRevenue : Nat
 cancellationsAndRefundsInSpecialAmount : Nat
 generalReportRevenue : Nat
 financeDirectorDiscretionaryAmount : Nat
 budgetActAmount : Option Nat
 deriving Repr,ToJson,FromJson

def validTransfer (x : FiscalInputs) :=
 2014≤x.calendarYear && x.calendarYear≤2030 && x.cancellationsAndRefundsInSpecialAmount≤x.specialReportRevenue
def discretionaryRequested (x : FiscalInputs) :=
 x.budgetActAmount.getD x.financeDirectorDiscretionaryAmount
def mandatoryAmount (x : FiscalInputs) :=
 x.specialReportRevenue - x.cancellationsAndRefundsInSpecialAmount
def otherLimit (x : FiscalInputs) := x.generalReportRevenue - x.specialReportRevenue

/-- Transfers go from the Greenhouse Gas Reduction Fund to the General
Fund. An above-cap proposed discretionary amount is left unresolved. -/
def financeNotice (x : FiscalInputs) : TransfersDue :=
 let y := x.calendarYear
 let special := decide (2018≤y)
 let general := decide (2022≤y)
 ⟨(y+1)*10000+501,if general then some (y*10000+(if y=2022 then 701 else 101)) else none,
   special,if special then some (mandatoryAmount x) else none,
   if general then some (otherLimit x) else none,
   if general && discretionaryRequested x≤otherLimit x then some (discretionaryRequested x) else none⟩

def reimbursementSchedule (x : FiscalInputs) :=
 if validTransfer x then some (financeNotice x) else none

theorem reported_separately (x : FiscalInputs) (v : TransfersDue) :
 reimbursementSchedule x=some v ↔ validTransfer x ∧
    v.comparisonToLegislatureAndFinanceBy=(x.calendarYear+1)*10000+501 ∧
    v.firstDayOfGeneralRevenueReport=(if x.calendarYear<2022 then none else
       some (if x.calendarYear=2022 then 20220701 else x.calendarYear*10000+101)) ∧
    (v.specialRevenueReportRequired ↔ 2018≤x.calendarYear) ∧
    v.mandatoryByJune30SubjectToConcurrence=(if x.calendarYear<2018 then none else some (mandatoryAmount x)) ∧
    v.optionalJuly31Ceiling=(if x.calendarYear<2022 then none else some (otherLimit x)) ∧
    v.permissibleDiscretionaryTransfer=(if x.calendarYear≥2022 ∧ discretionaryRequested x≤otherLimit x
      then some (discretionaryRequested x) else none) := by
 cases v
 simp [reimbursementSchedule,financeNotice];grind
end TaxLaw.SaleExemptionsLaw
