import TaxLaw.BusinessCreditEffects
import TaxLaw.EmployerServices

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive TipService where
  | foodOrBeverage | hairOrBarber | nails | esthetics | bodyOrSpa | other
  deriving Repr, DecidableEq, ToJson, FromJson

/-- One employee and receipt month. Customer tips and cash wages are totals
    for that month. Medicare-only creditable tips come from the payroll record.
    The ordinary 6.2% and 1.45% employer rates must apply. -/
structure TippedMonth where
  employee : Nat
  yearOfReceipt : Nat
  monthOfReceipt : Nat
  service : TipService
  tippingCustomary : Bool
  deemedEmployerPayment3121q : Bool
  employerTax3111PaidOrIncurredThisYear : Bool
  employeeReported6053 : Bool
  minutesWorked : Nat
  wagesWithoutTipsCents : Nat
  customerTipsCents : Nat
  creditableMedicareOnlyCents : Nat
  deriving Repr, ToJson, FromJson

def tipKind : TipService → EmployerCredit.Tips
  | .foodOrBeverage => .serving
  | .other => .other
  | _ => .beauty

-- Treat each amount as sixtieths of cents and express hours in minutes.
def tipMonth (q : TippedMonth) : EmployerCredit.Month :=
  ⟨tipKind q.service,
    q.tippingCustomary && q.deemedEmployerPayment3121q && q.employerTax3111PaidOrIncurredThisYear,
    q.minutesWorked,60*q.wagesWithoutTipsCents,60*q.customerTipsCents,60*q.creditableMedicareOnlyCents⟩

def tipBasis (q : TippedMonth) := EmployerCredit.creditableTips (tipMonth q)
def employerTax (q : TippedMonth) := EmployerCredit.weightedFICA (tipMonth q)

theorem reported_or_unreported (q : TippedMonth) (b : Bool) :
    employerTax {q with employeeReported6053 := b} = employerTax q := rfl

theorem no_more_than_fica (q : TippedMonth) :
    145 * tipBasis q ≤ employerTax q ∧ employerTax q ≤ 765 * tipBasis q := by
  unfold employerTax EmployerCredit.weightedFICA tipBasis
  omega

structure TipYear where
  months : List TippedMonth
  monthlyWagesAndApplicableRatesConfirmed : Bool
  electOut : Bool
  deriving Repr, ToJson, FromJson

def tipLedgerKnown (y : TipYear) :=
  y.monthlyWagesAndApplicableRatesConfirmed &&
    decide (y.months.map fun m => (m.employee,m.yearOfReceipt,m.monthOfReceipt)).Nodup &&
    y.months.all (fun m => 0 < m.yearOfReceipt && m.yearOfReceipt ≤ 2025 &&
      1 ≤ m.monthOfReceipt && m.monthOfReceipt ≤ 12 &&
      60*m.creditableMedicareOnlyCents ≤ tipBasis m)

def tipTax (y : TipYear) := (y.months.map employerTax).sum
def tipTaxDenominator := 60*100*10000

def tipRows (y : TipYear) : CreditRows :=
  let ok := tipLedgerKnown y
  let active := ok && !y.electOut
  let applies := fun k => active && y.months.any (fun m => m.service == k && m.tippingCustomary)
  let basis := (y.months.map tipBasis).sum
  let amount := CreditEffect.fractionalDollars (tipTax y) tipTaxDenominator
  [[clause ok y.electOut amount,
    clause (!ok && !y.electOut) False (.review "Verify one record per employee and receipt month, cash wages and taxable portion above the wage base.")],
   [note active "Determine excess tax separately for each employee-month."],
   [fractional active basis 6000],
   [note (active && y.months.any (·.deemedEmployerPayment3121q))
     "Tips deemed paid under §3121(q) can qualify whether reported or unreported."],
   [note active "Subtract any shortfall against $5.15 an hour for food or beverages and $7.25 for beauty services."],
   [note active "Only customer or client tips in the listed customary services qualify."],
   [note (applies .foodOrBeverage) "Provision, delivery or service of food or beverages for consumption."],
   [note (active && y.months.any (fun m => tipKind m.service == .beauty && m.tippingCustomary))
     "Qualified beauty services from 2025."],
   [note (applies .hairOrBarber) "Barbering and hair care."],
   [note (applies .nails) "Nail care."],
   [note (applies .esthetics) "Esthetics."],
   [note (applies .bodyOrSpa) "Body and spa treatments."],
   [clause ok y.electOut amount, note active "Disallow this employer-tax deduction."],
   [note y.electOut "Election removes both credit and deduction adjustment."]]

-- Form 8846 (2025), October example. Replace only the type of service.
def tippedWorkerMonth (kind : TipService) : TippedMonth :=
  ⟨1,2025,10,kind,true,true,true,true,6000,37500,45000,0⟩

def tippedWorker (kind : TipService) : TipYear := ⟨[tippedWorkerMonth kind],true,false⟩

theorem form_8846_examples :
    tipBasis (tippedWorkerMonth .foodOrBeverage) = 310*6000 ∧
    tipBasis (tippedWorkerMonth .hairOrBarber) = 100*6000 ∧
    tipTax (tippedWorker .hairOrBarber) * 100 = 765 * tipTaxDenominator := by
  decide +kernel

end TaxLaw.BusinessCreditsLaw
