import TaxLaw.CheckFederalPay
import TaxLaw.WageWithholding
import TaxLaw.TipsByEmployeeMonth

namespace TaxLaw.CheckFederalTipAndPayroll
open Lean StatutoryCheck

open BusinessCreditsLaw (TippedMonth TipYear tipLedgerKnown tipTax tipBasis employerTax)
def taxableTips (m : TippedMonth) : Nat :=
  let pay := (if m.service = .foodOrBeverage then 515 else 725) * m.minutesWorked
  if m.service = .other ∨ ¬m.tippingCustomary ∨ ¬m.deemedEmployerPayment3121q ∨
       ¬m.employerTax3111PaidOrIncurredThisYear then 0
  else min (60*m.customerTipsCents) (60*(m.customerTipsCents+m.wagesWithoutTipsCents)-pay)

def creditMonth (m : TippedMonth) : Nat :=
  let total := taxableTips m
  let medicareOnly := min total (60*m.creditableMedicareOnlyCents)
  145*medicareOnly + 765*(total-medicareOnly)

theorem each_month (m : TippedMonth) : employerTax m = creditMonth m := by
  have basis : tipBasis m = taxableTips m := by
    cases t : m.service <;>
      simp [tipBasis,BusinessCreditsLaw.tipMonth,BusinessCreditsLaw.tipKind,
        EmployerCredit.creditableTips,taxableTips,t] <;> grind
  unfold creditMonth
  rw [← basis]
  change 145*tipBasis m + 620*(tipBasis m-60*m.creditableMedicareOnlyCents) = _
  dsimp only
  omega

structure Taxes where
  creditNumerator : Nat
  employerDeductionReducedNumerator : Nat
  denominator : Nat
  deriving Repr, ToJson, DecidableEq

private def monthsNeeded : Outcome Taxes :=
  .needs "Check employee-months and the employer Social Security wage base."
def fica (x : TipYear) : Outcome Taxes :=
  if x.electOut then .outside
  else if tipLedgerKnown x then .ordinary ⟨tipTax x,tipTax x,BusinessCreditsLaw.tipTaxDenominator⟩
  else monthsNeeded

def Annual (x : TipYear) (y : Outcome Taxes) : Prop :=
  (x.electOut ∧ y = .outside) ∨
    (¬x.electOut ∧ ((¬tipLedgerKnown x ∧ y = monthsNeeded) ∨
     (tipLedgerKnown x ∧ y = .ordinary
       ⟨(x.months.map creditMonth).sum,(x.months.map creditMonth).sum,60000000⟩)))

theorem credit_agrees (x : TipYear) (y : Outcome Taxes) : fica x = y ↔ Annual x y := by
  simp [Annual,fica,tipTax,BusinessCreditsLaw.tipTaxDenominator,funext each_month]
  grind

def employer := rule _ fica credit_agrees (BusinessCreditsLaw.tippedWorker .nails)

structure Pay where
  mandatoryCents : Nat
  optionalFlatCents : Option Nat
  wagesForRegularTable : Nat
  deriving Repr, ToJson, DecidableEq
def supplemental (x : Withheld.ExtraPay) : Outcome Pay :=
  let low := Withheld.lowBand x
  let high := x.now - low
  if Withheld.flat x || low == 0 then .ordinary ⟨37*high,some (22*low),0⟩
  else .special ⟨37*high,none,low⟩

def PayDuty (x : Withheld.ExtraPay) (y : Outcome Pay) : Prop :=
  let high := (x.now + x.earlierSupplemental - 1000000) - (x.earlierSupplemental - 1000000)
  let elective := x.eligibleFlatSeparateAndChosenBoth ∧ x.regularWithholdingCurrentOrPrior
  ((elective ∨ high = x.now) ∧ y = .ordinary ⟨37*high,some (22*(x.now-high)),0⟩) ∨
  (¬elective ∧ high < x.now ∧ y = .special ⟨37*high,none,x.now-high⟩)

theorem rates_2025 (x : Withheld.ExtraPay) (y : Outcome Pay) :
    supplemental x = y ↔ PayDuty x y := by
  have h : x.now + x.earlierSupplemental - 1000000 - (x.earlierSupplemental - 1000000)
       = x.now - Withheld.lowBand x := by unfold Withheld.lowBand; omega
  have hi : Withheld.lowBand x ≤ x.now := by unfold Withheld.lowBand; omega
  simp [supplemental,PayDuty,Withheld.flat,h]
  grind
def payroll := rule _ supplemental rates_2025 ⟨999900,150,true,true,false⟩

theorem year_crosses_million :
    supplemental ⟨999900,150,true,true,false⟩ = .ordinary ⟨1850,some 2200,0⟩ ∧
    supplemental ⟨999900,150,false,true,false⟩ = .special ⟨1850,none,100⟩ := by decide +kernel

open CheckFederalPay
structure ExtraDeductions where
  tipsCents : Nat
  overtimeCents : Nat
  deriving Repr, ToJson, DecidableEq
def sum224225 (x : Facts) : Outcome ExtraDeductions :=
  if dataOK true x then .ordinary ⟨(resolve true x).roundedCents,(resolve false x).roundedCents⟩
  else .needs missingPay

theorem part_vii (x : Facts) (y : Outcome ExtraDeductions) :
    sum224225 x = y ↔ (dataOK true x ∧
      y = .ordinary ⟨(allowed x .tips2025+6)/12,(allowed x .overtime+6)/12⟩) ∨
    (¬dataOK true x ∧ y = .needs missingPay) := by
  by_cases h : dataOK true x <;> simp [sum224225,resolve,h,full_steps_after_cap,eq_comm]

def deductions := rule _ sum224225 part_vii dual

structure Trade where
  pay : Facts
  netQBIIncluding224Cents : Nat
  taxableBefore211And199ACents : Nat
  netCapitalGainIncludingQualifiedDividendsCents : Nat
  deriving Repr, ToJson, FromJson
structure Business where
  taxableBefore199ACents : Nat
  adjustedTradeCents : Nat
  deductionCents : Nat
  deriving Repr, ToJson, DecidableEq

def ready (x : Trade) : Bool :=
  dataOK true x.pay && x.pay.spousePayroll.employmentAndTrades.isEmpty &&
    (match x.pay.payroll.employmentAndTrades with
     | [w] => w.nonemployee.isSome
     | _ => false)
private def review : Outcome Business := .needs "Check tip allocation, business income and Form 8995-A."
def trade (x : Trade) : Outcome Business :=
  let tips := (resolve true x.pay).roundedCents
  let ti := x.taxableBefore211And199ACents - tips - (resolve false x.pay).roundedCents
  let net := x.netQBIIncluding224Cents - tips
  let high := if CheckFederalSenior.joint x.pay.persons then 39460000 else 19730000
  if ready x && tips ≤ x.netQBIIncluding224Cents && ti ≤ high then
    .ordinary ⟨ti,net,(min net (ti-x.netCapitalGainIncludingQualifiedDividendsCents)+2)/5⟩
  else review

def Sole (x : Trade) (y : Outcome Business) : Prop :=
  let tips := (allowed x.pay .tips2025+6)/12
  let ti := x.taxableBefore211And199ACents-(tips+(allowed x.pay .overtime+6)/12)
  let cap := if x.pay.persons.filing = .mfj then 39460000 else 19730000
  let net := x.netQBIIncluding224Cents - tips
  if ready x ∧ tips ≤ x.netQBIIncluding224Cents ∧ ti ≤ cap then
    y = .ordinary ⟨ti,net,min ((net+2)/5) ((ti-x.netCapitalGainIncludingQualifiedDividendsCents+2)/5)⟩
  else y = review

theorem tip_not_counted_twice (x : Trade) (y : Outcome Business) : trade x = y ↔ Sole x y := by
  have splitMin (a b : Nat) : (min a b+2)/5 = min ((a+2)/5) ((b+2)/5) := by omega
  simp only [trade,Sole,resolve,full_steps_after_cap,ite_true,Bool.false_eq_true,ite_false,
    splitMin,Nat.sub_sub,CheckFederalSenior.joint,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  split <;> split <;> exact eq_comm

def stylist : Trade :=
  ⟨{dual with payroll.employmentAndTrades :=
       [⟨[{CheckFederalTips.cafe with record := .necWithRecords}],some ⟨9000000,1000000⟩,false⟩]},
    8750000,26000000,5000000⟩
def scheduleC := rule _ trade tip_not_counted_twice stylist

theorem retained_tip :
    trade stylist = .ordinary ⟨25142800,8000000,1600000⟩ := by decide +kernel
end TaxLaw.CheckFederalTipAndPayroll
