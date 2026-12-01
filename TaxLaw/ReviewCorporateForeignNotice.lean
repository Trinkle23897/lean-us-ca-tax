import TaxLaw.ReviewEvidence
import TaxLaw.ReviewCorporateSolicitationDays
import TaxLaw.SpecificCivilAssessments
import TaxLaw.AccruedForeignTax
import TaxLaw.Procedure

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)

/-- All amounts for one foreign country and affected year, already
    netted across the year's currency changes under §1.905-3(b)(1)(i). -/
structure CountryCurrency where
  initialCents : Nat
  changeCents : Int
  deriving Repr, ToJson, FromJson

def smallCurrencyChange (c : CountryCurrency) : Bool :=
  c.changeCents.natAbs < 1000000 && c.changeCents.natAbs*50 < c.initialCents

inductive ForeignEvent where
  | accrualOrRefund (facts : International.Accrual)
  | paymentAfterTwoYears (paidCents : Nat)
  | changedAccrual (priorCents finalCents : Nat)
  | cashLiabilityReduced (paidAndCredited finalLiability : Nat)
  /-- Use only for taxes translated at payment and a change due solely to currency. -/
  | paymentDateCurrencyOnly (deemedPaid960 : Bool) (eachCountry : List CountryCurrency)
  | creditDeductionElection (formerlyCredit nowCredit : Bool)
  | liabilityChange (affectsDistributionOr951or951Aor1293orHighTax : Bool)
  | deferredPlan404A (priorForeignDeduction adjustedForeignDeduction : Nat)
  deriving Repr, ToJson, FromJson

def requiresRedetermination : ForeignEvent → Option Bool
  | .accrualOrRefund a => some (International.recalculate a)
  | .paymentAfterTwoYears n => some (n > 0)
  | .changedAccrual a b | .deferredPlan404A a b => some (a != b)
  | .cashLiabilityReduced a b => some (b < a)
  | .creditDeductionElection a b => some (a != b)
  | .liabilityChange b => some b
  | .paymentDateCurrencyOnly deemed xs =>
    if xs.isEmpty || xs.any (·.initialCents == 0) then none
    else some (xs.any (·.changeCents != 0) && (deemed || !xs.all smallCurrencyChange))

structure ForeignNotice where
  event : ForeignEvent
  /-- One affected year, after redetermining applicable credits and carryovers.
      A positive change is the attributable deficiency in this year. -/
  changeInUSTaxCents : Int
  changesOtherYears : Bool
  /-- Include extensions and §7503. Special combined, pass-through or
      examiner arrangements use their actual §1.905-4(b) notice deadline. -/
  applicableNoticeDeadline : Option Date
  noticeCompleted : Option Date
  asOf : Date
  cause : ReasonableCause
  willfulNeglect : Bool
  deriving Repr, ToJson, FromJson

def monthsStarted (due stop : Date) : Nat :=
  if due.stamp ≥ stop.stamp then 0
  else
    let elapsed := (12*stop.year+stop.month) - (12*due.year+due.month)
    elapsed + (if (Procedure.months due elapsed).stamp < stop.stamp then 1 else 0)

def chargedNoticePeriods (x : ForeignNotice) : Option Nat := do
  if x.changeInUSTaxCents ≤ 0 then return 0
  if !(← requiresRedetermination x.event) then return 0
  if !x.willfulNeglect && x.cause == .established then return 0
  let due ← x.applicableNoticeDeadline
  guard (due.valid && x.asOf.valid && x.noticeCompleted.all Date.valid)
  let received := x.noticeCompleted.getD x.asOf
  let through := if received.stamp ≤ x.asOf.stamp then received else x.asOf
  let periods := monthsStarted due through
  if periods != 0 && !x.willfulNeglect && x.cause == .pending then none else some periods

/-- The original assessment multiplies dollar input by the statutory
    percentage to yield cents. Scaling the input to cents yields hundredths
    of a cent, avoiding intermediate rounding. -/
def additionHundredths (x : ForeignNotice) : Option Nat := do
  let periods ← chargedNoticePeriods x
  let outcome := BusinessCreditsLaw.foreignCreditChangeValue
    ⟨true,false,periods,x.changeInUSTaxCents.toNat⟩
  return BusinessCreditsLaw.assessedCents outcome

def foreignNoticeTerms (x : ForeignNotice) : List (Norm Effect) :=
  let required := requiresRedetermination x.event
  let plan := x.event matches .deferredPlan404A ..
  let currency := match x.event with
    | .paymentDateCurrencyOnly _ xs => xs.any (·.changeCents != 0)
    | _ => false
  let amount := additionHundredths x
  [clause (required == some true && plan) False (.duty "Notify the IRS of the adjusted foreign deduction under section 404A(g)(2)(B)."),
   clause (required == some true && !plan) False (.duty "Report the section 905(c) redetermination under section 1.905-4."),
   clause (required == some true && x.changeInUSTaxCents > 0) False
     (.duty "Normally notify by the extended return deadline for the redetermination year. Apply any section 1.905-4(b) alternative."),
   clause (required == some true && !plan && x.changeInUSTaxCents == 0 && !x.changesOtherYears) False
     (.right "Notify by statement with the original return for the redetermination year if no year's U.S. tax changes."),
   clause (required == some true && x.changeInUSTaxCents < 0) False (.reference "US:6511"),
   clause (required == some false && currency) False (.duty "Adjust the payment year's U.S. tax for the currency difference."),
   clause (required.isNone || amount.isNone) False
     (.missing "Country totals, applicable notice and filing dates or a pending reasonable-cause determination."),
   clause amount.isSome False (.ratio (amount.getD 0) 10000)]

def lateForeignRefund : ForeignNotice :=
  ⟨.accrualOrRefund ⟨true,false,false,0,800,true,false,150,false⟩,15000,false,
    some ⟨2025,4,15⟩,some ⟨2025,10,1⟩,⟨2025,10,1⟩,.notShown,false⟩

def noticeReview : Rule := rule foreignNoticeTerms lateForeignRefund

theorem notice_class_and_month_cap :
    let balance (change : Int) := ForeignEvent.paymentDateCurrencyOnly false [⟨100000,change⟩]
    requiresRedetermination (balance (-1999)) = some false ∧
    requiresRedetermination (balance (-2000)) = some true ∧
    requiresRedetermination (.deferredPlan404A 105 100) = some true ∧
    chargedNoticePeriods lateForeignRefund = some 6 ∧
    additionHundredths lateForeignRefund = some 375000 ∧
    additionHundredths {lateForeignRefund with cause := .established} = some 0 ∧
    additionHundredths {lateForeignRefund with cause := .pending} = none ∧
    additionHundredths {lateForeignRefund with noticeCompleted := some ⟨2025,5,16⟩} = some 150000 :=
  by decide +kernel

end TaxLaw.ReviewCorporate
