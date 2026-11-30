import TaxLaw.WageTaxRecipient
import TaxLaw.Payments

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

inductive WithholdingType where
  | wage3402 | otherChapter24 | backup3406
  deriving Repr, DecidableEq, ToJson, FromJson
structure SourcePayment where
  source : WithholdingType
  received : Date
  withheld : Date
  creditCents : Nat
  deriving Repr, ToJson, FromJson

structure WithholdingLedger where
  starts : List Date
  selectedStart : Date
  payments : List SourcePayment
  firstWorker2025 : Option CoveredWorker
  spouseWorker2025 : Option CoveredWorker
  recipientAmountsAndAllStartsVerified : Bool
  deriving Repr, ToJson, FromJson

def withheldPeriod (x : WithholdingLedger) (q : SourcePayment) :=
  if q.source == .backup3406 then
    let earlier := x.starts.filter (fun d => d.stamp ≤ q.received.stamp)
    (earlier.map Date.stamp).max?
  else Marketplace.startDate x.starts (.chapter24 q.withheld.year)
def specialPeriod (x : WithholdingLedger) := Marketplace.startDate x.starts (.payrollSpecialRefund 2025)
def withholdingKnown (x : WithholdingLedger) :=
  x.recipientAmountsAndAllStartsVerified && x.starts.all Date.valid &&
    decide (x.starts.map Date.stamp).Nodup && x.starts.contains x.selectedStart &&
    x.selectedStart.year == 2025 && x.firstWorker2025.all workerAmountsKnown &&
    x.spouseWorker2025.all workerAmountsKnown &&
    x.payments.all (fun p => p.received.valid && p.withheld.valid && (withheldPeriod x p).isSome)

def postedSource (x : WithholdingLedger) (source : WithholdingType) :=
  ((x.payments.filter (fun p =>
    p.source == source && withheldPeriod x p == some x.selectedStart.stamp)).map SourcePayment.creditCents).sum
def payrollExcessPosted (x : WithholdingLedger) :=
  if specialPeriod x == some x.selectedStart.stamp then
    (x.firstWorker2025.map specialCredit).getD 0 + (x.spouseWorker2025.map specialCredit).getD 0
  else 0
def chapter24Cents (x : WithholdingLedger) :=
  postedSource x .wage3402 + postedSource x .otherChapter24 + postedSource x .backup3406
def wageCredit31Dollars (x : WithholdingLedger) :=
  Payroll.dollars (postedSource x .wage3402) + Payroll.dollars (payrollExcessPosted x)
def other31Dollars (x : WithholdingLedger) :=
  Payroll.dollars (postedSource x .otherChapter24 + postedSource x .backup3406)
/-- Dollar amounts for §6654(g). §31(b) treats the payroll credit as
    withheld under §3402. §33 and §34 are outside both fields. -/
def credit31Amounts (x : WithholdingLedger) : Option (Nat × Nat) :=
  if withholdingKnown x then some (wageCredit31Dollars x,other31Dollars x) else none

/-- Populate the ordinary equal-installment payment ledger once. -/
def withholdingDeposits (x : WithholdingLedger) (deposits : Payments.Deposits) : Option Payments.Deposits := do
  let (w,n) ← credit31Amounts x
  guard (x.selectedStart.stamp == 20250101 && (x.starts.filter (·.year == 2025)).length == 1)
  guard (deposits.withheld == 0 || deposits.withheld == w+n)
  return {deposits with withheld := w+n}

def wageCreditRows (x : WithholdingLedger) : CreditRows :=
  let a := withholdingKnown x
  let last := specialPeriod x == some x.selectedStart.stamp
  [[clause a False (.cents (chapter24Cents x)), money a (wageCredit31Dollars x+other31Dollars x),
    requireReview (!a) "Confirm recipient, dates, tax-year boundaries, actual withholding and distinct employers."],
   [clause a (!last) (.date x.selectedStart)],
   [clause a False (.cents (payrollExcessPosted x)),money a (wageCredit31Dollars x)],
   [clause a (!last) (.date x.selectedStart)],
   [clause a False (.cents (postedSource x .backup3406)),money a (other31Dollars x)]]

def wageYear2025 : WithholdingLedger :=
  let jan : Date := ⟨2025,1,1⟩
  let feb : Date := ⟨2025,2,14⟩
  let payments := [SourcePayment.mk .wage3402 feb feb 1490000, ⟨.backup3406,feb,⟨2025,7,12⟩,105000⟩]
  ⟨[jan],jan,payments,some twoPayers,none,true⟩
def splitYearLedger (second : Bool) :=
  let new : Date := ⟨2025,6,1⟩
  {wageYear2025 with starts := new::wageYear2025.starts,selectedStart := if second then new else wageYear2025.selectedStart}

theorem shortened_tax_year_withholding :
    credit31Amounts wageYear2025 = some (16760,1050) ∧
    credit31Amounts (splitYearLedger false) = some (0,1050) ∧
    credit31Amounts (splitYearLedger true) = some (16760,0) := by decide +kernel

theorem wage_excess_follows_last_period (x : WithholdingLedger)
    (notLast : specialPeriod x ≠ some x.selectedStart.stamp) : payrollExcessPosted x = 0 := by
  simp [payrollExcessPosted,notLast]

end TaxLaw.BusinessCreditsLaw
