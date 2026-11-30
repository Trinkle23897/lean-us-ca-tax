import TaxLaw.FundDefinitions

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ExcessEvent where
  | cash | sale | qefSale | qefDividend | nonrecognitionTransfer | firstMark | inheritance
  deriving Repr, DecidableEq, ToJson, FromJson

structure ExcessYear where
  year : Nat
  chargeDays : Nat
  topRateBP : Nat
  due : Date
  interest : List Reciprocal.Span
  foreignLimit904 : Nat := 0
  deriving Repr, ToJson, FromJson

/-- Calendar-year holder. All dividend amounts up to the conversion
    are in the original currency. Prior years are annualized, newest
    first, adjusted for splits, predecessors, taxed funds and trusts. -/
structure ExcessTransaction where
  event : ExcessEvent
  eventDay : Date
  holdingStarts : Date
  firstPficYearStarts : Date
  usHolderPFIC : Bool
  fullQefHistory : Bool := false
  currentMarking : Bool := false
  firstMarkAfterNonQef : Bool := false
  markingLastEnded : Option Nat := none
  newQefAndHeldFirstDay : Bool := false
  cfc : Bool := false
  valueEstablished : Bool := false
  electionOrRegulatedTransfer : Bool := false
  decedentAlwaysNRA : Bool := false
  post1986AttributedEP : Nat := 0
  priorAnnualized : List Nat := []
  totalAnnualizedDistributions : Nat := 0
  distribution : Nat := 0
  exchangeNumerator : Nat := 1
  exchangeDenominator : Nat := 1
  valueOrProceedsOr1014 : Nat
  basis : Nat
  creditable901Withholding : Nat := 0
  gainDividend1248 : Bool := false
  dividendElectionCurrentDays : Nat := 0
  dividendElectionBeforeDays : Nat := 0
  earlier : List ExcessYear
  currentDue : Date
  confirmedAdjustedBlockAndRates : Bool
  deriving Repr, ToJson, FromJson

def inChargeRegime (x : ExcessTransaction) :=
  x.usHolderPFIC && !x.fullQefHistory && (!x.currentMarking || x.firstMarkAfterNonQef)

def chargeEventAllowed (x : ExcessTransaction) :=
  let q := x.newQefAndHeldFirstDay && x.electionOrRegulatedTransfer
  inChargeRegime x && match x.event with
    | .qefSale => q && x.valueEstablished
    | .qefDividend => q && x.cfc
    | .firstMark => x.currentMarking && x.firstMarkAfterNonQef && x.eventDay.stamp == 20251231
    | .nonrecognitionTransfer => x.electionOrRegulatedTransfer
    | .inheritance => false
    | _ => true

def currentDividend (x : ExcessTransaction) :=
  Markets.scaled x.distribution x.exchangeNumerator x.exchangeDenominator

def pficPositiveGain (x : ExcessTransaction) := x.valueOrProceedsOr1014-x.basis

/-- Use a common unrounded fractional excess for all distributions
    of the lot. Translate the actual payment's fraction at its own
    exchange rate, rounding to dollars once. -/
def paymentExcess (x : ExcessTransaction) :=
  let prior := x.priorAnnualized.take 3
  let base := x.totalAnnualizedDistributions * (4*prior.length)
  if prior.isEmpty || x.holdingStarts.year == 2025 then 0
  else Markets.scaled x.distribution ((base-5*prior.sum)*x.exchangeNumerator)
    (base*x.exchangeDenominator)

def eventExcess (x : ExcessTransaction) :=
  match x.event with
  | .cash => paymentExcess x
  | .qefDividend => x.post1986AttributedEP
  | .inheritance => 0
  | _ => pficPositiveGain x

def foreignOnExcess (x : ExcessTransaction) :=
  if x.event == .cash then
    Markets.scaled x.creditable901Withholding (eventExcess x) (currentDividend x)
  else if x.gainDividend1248 || x.event == .qefDividend then x.creditable901Withholding else 0

def ordinaryDays (x : ExcessTransaction) : Nat × Nat :=
  if x.event == .qefDividend then (x.dividendElectionCurrentDays,x.dividendElectionBeforeDays)
  else
    let year := civilDay ⟨2025,1,1⟩
    let start := civilDay x.holdingStarts
    (civilDay x.eventDay+1-max start year,min (civilDay x.firstPficYearStarts) year-start)

def priorYearDays (x : ExcessTransaction) (y : Nat) :=
  civilDay ⟨y+1,1,1⟩ - max (civilDay ⟨y,1,1⟩)
    (max (civilDay x.firstPficYearStarts) (civilDay x.holdingStarts))

def pficInterestYears (x : ExcessTransaction) :=
  (x.earlier.map (·.chargeDays)).sum

def validPficYear (x : ExcessTransaction) (e : ExcessYear) :=
  let full := priorYearDays x e.year
  e.year ≥ 1987 && e.year < 2025 && e.chargeDays > 0 && e.chargeDays ≤ full &&
    (x.event == .qefDividend || e.chargeDays == full) &&
    e.topRateBP > 0 && e.topRateBP ≤ 10000 && e.due.valid && e.year+1 == e.due.year &&
    (e.interest.map (·.days)).sum == civilDay x.currentDue - civilDay e.due

structure PficYearBill where
  year : Nat
  allocated : Nat
  rawTax : Nat
  foreignAssigned : Nat
  foreignUsed : Nat
  interestCents : Nat
  deriving Repr, DecidableEq, ToJson

/-- Successive differences make whole-dollar slices reconcile even
    when several annual allocations independently round up. -/
def perDayPart (amount start days total : Nat) :=
  Markets.scaled amount (start+days) total - Markets.scaled amount start total

def perYearBill (amount foreign total start : Nat) : List ExcessYear → List PficYearBill
  | [] => []
  | y::ys =>
    let allocated := perDayPart amount start y.chargeDays total
    let credit := perDayPart foreign start y.chargeDays total
    let tax := Markets.scaled allocated y.topRateBP 10000
    let used := min tax (min credit y.foreignLimit904)
    let interest := Reciprocal.interestCents (100*(tax-used)) y.interest
    ⟨y.year,allocated,tax,credit,used,interest⟩ ::
      perYearBill amount foreign total (start+y.chargeDays) ys

structure FundAssessment where
  excess : Nat
  days : Nat
  beforeOrdinary : Nat
  currentOrdinary : Nat
  creditToCurrent : Nat
  past : List PficYearBill
  deriving Repr, DecidableEq, ToJson

def billedTax (a : FundAssessment) := (a.past.map (fun b => b.rawTax-b.foreignUsed)).sum
def billedInterest (a : FundAssessment) := (a.past.map (·.interestCents)).sum
def chargedPrior (a : FundAssessment) := (a.past.map (·.allocated)).sum

def assessPFIC (x : ExcessTransaction) : Option FundAssessment := do
  guard (x.confirmedAdjustedBlockAndRates && chargeEventAllowed x &&
    x.holdingStarts.valid && x.firstPficYearStarts.valid && x.eventDay.valid2025 &&
    x.holdingStarts.stamp ≤ x.eventDay.stamp && x.firstPficYearStarts.year > 1986 &&
    x.firstPficYearStarts.stamp ≤ x.eventDay.stamp &&
    x.currentDue.valid && x.currentDue.year == 2026 &&
    x.markingLastEnded.all (fun y => x.holdingStarts.stamp == 10000*(y+1)+101))
  if x.event == .cash then
    guard (x.exchangeNumerator > 0 && x.exchangeDenominator > 0 &&
      x.distribution > 0 && x.distribution ≤ x.totalAnnualizedDistributions &&
      (x.priorAnnualized.take 3).length == min 3 (2025-x.holdingStarts.year))
  let (current,before) := ordinaryDays x
  let years := x.earlier.map (·.year)
  let earlier := pficInterestYears x
  let days := current+before+earlier
  let calendar := civilDay x.eventDay+1-civilDay x.holdingStarts
  let bounds := ordinaryDays {x with event := .sale}
  guard (days > 0 && current ≤ bounds.1 && before ≤ bounds.2 && days ≤ calendar &&
    (x.event == .qefDividend || days == calendar) &&
    x.earlier.all (validPficYear x) && years.eraseDups == years)
  let exc := eventExcess x
  let tax := foreignOnExcess x
  let past := perYearBill exc tax days 0 x.earlier
  return ⟨exc,days,perDayPart exc earlier before days,perDayPart exc (earlier+before) current days,
    perDayPart tax earlier (current+before) days,past⟩

def excessBasis (x : ExcessTransaction) :=
  if x.event == .inheritance then
    if x.decedentAlwaysNRA then x.valueOrProceedsOr1014 else min x.valueOrProceedsOr1014 x.basis
  else x.basis+eventExcess x

def fundExcessRows (x : ExcessTransaction) : TradeRows :=
  let a := assessPFIC x
  let ok := a.isSome
  let r := a.getD ⟨0,0,0,0,0,[]⟩
  let e := x.event
  let cash := ok && e == .cash
  let sale := ok && e == .qefSale
  let div := ok && e == .qefDividend
  let death := inChargeRegime x && e == .inheritance
  let deemed := ok && e == .nonrecognitionTransfer
  let credit := ok && x.creditable901Withholding>0
  let prior := x.priorAnnualized.take 3
  let add := 100*billedTax r+billedInterest r
  let starts := x.earlier.map (fun y => dateIf ok y.due)
  [[valueIf ok r.excess,checkIf (chargeEventAllowed x && !ok) "Verify adjusted lot, annual history, dates, rates and credit limits"],
   [ratioIf ok r.excess r.days],[valueIf ok (r.currentOrdinary+r.beforeOrdinary)],
   [valueIf ok r.currentOrdinary],[valueIf ok r.beforeOrdinary],[ratioIf ok add 100],
   [valueIf (ok && e != .cash && !div) (pficPositiveGain x)],[countIf ok r.days],
   [dateIf ok x.holdingStarts],[dateIf cash x.eventDay],[dateIf (ok && x.markingLastEnded.isSome) x.holdingStarts],
   [countIf ok x.eventDay.year],[valueIf cash r.excess],
   [valueIf cash (currentDividend x)],
   [valueIf cash (Markets.excessCash prior x.totalAnnualizedDistributions)],
   [valueIf cash x.totalAnnualizedDistributions],[ratioIf cash (5*prior.sum) (4*prior.length)],
   [traceIf cash "Include prior excess only to extent in gross income under (a)(1)(B)"],
   [valueIf (cash && x.holdingStarts.year == 2025) r.excess],
   [traceIf cash "Regulatory block adjustments"],
   [dateIf cash x.holdingStarts],[traceIf cash "Adjust stock splits and stock dividends"],
   [valueIf cash x.totalAnnualizedDistributions],[traceIf cash "Include predecessor distributions for tacked days"],
   [ratioIf cash x.exchangeNumerator x.exchangeDenominator],
   [traceIf cash "Adjust §959 and §1293 exclusions"],[traceIf cash "Adjust for §642(c) trust deduction"],
   [valueIf ok (chargedPrior r)],[ratioIf ok add 100],
   [valueIf ok (billedTax r)],[ratioIf ok (billedInterest r) 100],
   [traceIf ok "Interest treated paid under §6601 on current due date"],
   [valueIf ok (r.past.map (·.rawTax)).sum],
   [countIf ok x.earlier.length],traceIf ok "Unextended annual start dates" :: starts,
   [dateIf ok x.currentDue],[ratioIf ok (billedInterest r) 100],[dateIf ok x.currentDue],
   [traceIf x.fullQefHistory "Pedigreed QEF excludes default charge"],
   [dateIf x.fullQefHistory x.firstPficYearStarts],[dateIf x.fullQefHistory x.holdingStarts],
   [traceIf (x.currentMarking && !x.firstMarkAfterNonQef) "Effective marking excludes default charge"],
   [traceIf sale "New QEF gain purge"],[traceIf sale "First effective QEF year"],
   [dateIf sale x.eventDay],[valueIf sale x.valueOrProceedsOr1014],[valueIf sale r.excess],
   [traceIf div "New QEF dividend purge"],[traceIf div "First effective QEF year"],
   [dateIf div x.eventDay],[traceIf div "CFC"],
   [valueIf div r.excess],[valueIf div x.post1986AttributedEP],
   [traceIf div "Treat as §1248(a) for §959(e)"],
   [traceIf (sale || div) "Purge consequences"],[valueIf (sale || div) (excessBasis x)],
   [dateIf (sale || div) x.eventDay],
   [traceIf (inChargeRegime x) "Apply former §1246(c)–(e) subject to transfer regulations"],
   [valueIf death (excessBasis x)],[valueIf (death && x.decedentAlwaysNRA) x.valueOrProceedsOr1014],
   [valueIf deemed r.excess],[valueIf deemed x.valueOrProceedsOr1014],[valueIf deemed x.basis],
   [valueIf deemed (excessBasis x)],
   [valueIf credit x.creditable901Withholding],[traceIf credit "Gross up distribution under §78"],
   [ratioIf credit (foreignOnExcess x) r.days],[traceIf credit "Allocate by holding days"],
   [valueIf credit r.creditToCurrent],[valueIf credit (r.past.map (·.foreignUsed)).sum],
   [traceIf credit "Withholding credit elected and allowable"],
   [valueIf credit x.creditable901Withholding],[valueIf credit (foreignOnExcess x)],
   [traceIf (credit && x.gainDividend1248) "Apply distribution credit rule to §1248 gain"]]

def chargeLot (e : ExcessEvent) : ExcessTransaction :=
  {event := e,eventDay := ⟨2025,12,31⟩,holdingStarts := ⟨2024,1,1⟩,
   firstPficYearStarts := ⟨2024,1,1⟩,usHolderPFIC := true,
   currentMarking := e == .firstMark,firstMarkAfterNonQef := e == .firstMark,
   valueOrProceedsOr1014 := 173100,basis := 100000,priorAnnualized := [10000],
   totalAnnualizedDistributions := 85600,distribution := 85600,
   earlier := [⟨2024,366,3700,⟨2025,4,15⟩,Markets.charge2024,20000⟩],
   currentDue := ⟨2026,4,15⟩,confirmedAdjustedBlockAndRates := true}

def excessAndNetCharge (x : ExcessTransaction) : Option (Nat × Nat × Nat) :=
  (assessPFIC x).map (fun a => (a.excess,chargedPrior a,billedTax a))

theorem income_charge_and_credit :
    excessAndNetCharge (chargeLot .sale) = some (73100,36600,13542) ∧
    excessAndNetCharge {(chargeLot .cash) with creditable901Withholding := 8560} =
      some (73100,36600,9882) ∧
    (assessPFIC {(chargeLot .sale) with earlier := []}).isNone = true :=
  by decide +kernel

theorem deemed_sale_no_loss :
    excessBasis {(chargeLot .qefSale) with valueOrProceedsOr1014 := 60000} = 100000 ∧
    excessBasis (chargeLot .inheritance) = 100000 ∧
    excessBasis {(chargeLot .inheritance) with decedentAlwaysNRA := true} = 173100 :=
  by decide +kernel

inductive ExcessTaxReading where
  | delayed (facts : ExcessTransaction)
  deriving Repr, ToJson, FromJson

def excessReturnsPlan : ExcessTaxReading → Plan TradeEffect
  | .delayed x => ⟨"US:1291",fundExcessRows x⟩

abbrev excessReturnsRule := readPlan excessReturnsPlan
theorem excessReturns_cases (k : String) (x : ExcessTaxReading) (v : Judgments TradeEffect) :
    resolve (excessReturnsRule k) x = some v ↔ permits (excessReturnsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
