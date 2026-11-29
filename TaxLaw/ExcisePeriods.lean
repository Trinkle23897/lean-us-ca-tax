import TaxLaw.ProductLossRelief
namespace TaxLaw.DrinkTaxes
open SourceReading Procedure Merchants Lean
inductive Cadence where
  | year | quarter | twiceMonthly
  deriving Repr,DecidableEq,ToJson
def cadence (liability : Nat) : Cadence :=
 if liability≤1000 then .year else if liability≤50000 then .quarter else .twiceMonthly
structure Period where
  priorSubjectLiabilityDollars : Nat
  reasonableExpectedAnnualDollars : Nat
  actuallyDueToDateDollars : Nat
  priorGrossForEftClassDollars : Nat
  actionDate : Date
  closedDays : List Date
  qualifyingOrdinaryDeferredDomesticPaymentNoChangeCatchupAndCalendarConfirmed : Bool
  deriving Repr,ToJson,FromJson
def frequency (p : Period) :=
 cadence (max (max p.priorSubjectLiabilityDollars p.reasonableExpectedAnnualDollars) p.actuallyDueToDateDollars)
def eft (p : Period) : Bool := p.priorGrossForEftClassDollars≥5000000
def sept (p : Period) := frequency p == .twiceMonthly && p.actionDate.month==9 &&
   p.actionDate.day>15 && p.actionDate.day ≤ (if eft p then 26 else 25)
def due (p : Period) : Date :=
 let d := p.actionDate
 match frequency p with
 | .year => ⟨d.year+1,1,14⟩
 | .quarter => months ⟨d.year,d.quarter*3,14⟩ 1
 | .twiceMonthly =>
   if sept p then ⟨d.year,9,if eft p then 29 else 28⟩
   else if d.day≤15 then Examination.add 14 {d with day:=15} else months {d with day:=14} 1
/-- Find the first open day going backwards within the month. Failure is
    explicit. The exceptional September Sunday moves forward one day. -/
def preceding (d : Date) (closed : List Date) :=
 ((List.range d.day).map (fun n => {d with day:=d.day-n})).find? (Secured.openDay closed)
def adjusted (p : Period) :=
 let d := due p
 if sept p && civilDay d % 7 == 6 then
   let next := Examination.add 1 d
   if Secured.openDay p.closedDays next then some next else none
 else preceding d p.closedDays
theorem preceding_correct (d : Date) (holidays : List Date) (chosen : Date)
  (h : preceding d holidays = some chosen) :
  Secured.openDay holidays chosen ∧ ∃ before after,
    ((List.range d.day).map (fun n => {d with day:=d.day-n})) = before ++ chosen :: after ∧
    ∀ day ∈ before, !(Secured.openDay holidays day) := List.find?_eq_some_iff_append.mp h
structure Obligation where
  filingPeriod : Cadence
  mandatoryEFT : Bool
  nominal : Date
  calendarAdjusted : Date
  septemberSafeHarborFractionOfPriorPeriod : Option (Nat × Nat)
  deriving Repr,ToJson,DecidableEq
def calendar (p : Period) : Except String Obligation := do
 if !p.qualifyingOrdinaryDeferredDomesticPaymentNoChangeCatchupAndCalendarConfirmed ||
    !p.actionDate.valid2025 || p.closedDays.any (fun d => !d.valid) ||
    frequency p != cadence (max p.priorSubjectLiabilityDollars p.reasonableExpectedAnnualDollars) then
   throw "Confirm aggregate liability, deferred return basis, class for EFT, calendar and special or transitional rules."
 let some a := adjusted p | throw "No preceding business day found in this month or special exception needs review."
 let fraction := if sept p then some (if eft p then (11,15) else (2,3)) else none
 return ⟨frequency p,eft p,due p,a,fraction⟩
def taxDay (amountDollars month day : Nat) : Period :=
 ⟨amountDollars,amountDollars,0,amountDollars,⟨2025,month,day⟩,[],true⟩
def periodic : Article "US:5061" := ⟨onFacts calendar⟩
def domesticPay : Article "US:5007" := ⟨periodic.rule⟩
theorem september_2025 : adjusted (taxDay 50001 9 25)=some ⟨2025,9,29⟩ ∧
  adjusted (taxDay 50001 9 26)=some ⟨2025,10,14⟩ ∧
  adjusted (taxDay 5000000 9 26)=some ⟨2025,9,29⟩ := by decide +kernel
end TaxLaw.DrinkTaxes
