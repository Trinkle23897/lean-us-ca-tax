import TaxLaw.ForeignCorporateReturn
import TaxLaw.StraddlingRates
namespace TaxLaw.EnterpriseLaw
open Lean
open AccountingYear (Computation RateChange transition)
open SmallFirm (Years Weighted effective)
def DaySplit (ca : Bool) (x : Years) (y : Weighted) :=
   let d := civilDay (effective x)
   y.beforeDays = d-civilDay x.fromDay ∧ y.onOrAfterDays = civilDay x.throughDay+1-d ∧
   y.numerator = x.oldYearFull*y.beforeDays + (if x.isRepeal then 0 else x.newYearFull)*y.onOrAfterDays ∧
   y.weightedTax = DRD.ratio 1 (y.beforeDays+y.onOrAfterDays) y.numerator ∧
   y.stateRefundOrCredit = (if ca then x.paidUnderOld-y.weightedTax else 0) ∧
   y.stateDueOnDemand = (if ca ∧ x.noticeAndDemand then y.weightedTax-x.paidUnderOld else 0)
theorem compute_for_entire_year (ca : Bool) (x : Years) (y : Weighted) :
    SmallFirm.weighted ca x = y ↔ DaySplit ca x y := by
   cases y
   simp only [SmallFirm.weighted,DaySplit,Weighted.mk.injEq,Bool.and_eq_true]
   grind
def goodDates (x : Years) :=
  x.fromDay.valid && x.throughDay.valid && x.statutoryChange.valid &&
      (effective x).valid && x.fromDay.stamp ≤ x.throughDay.stamp
def Changed (x : RateChange) := x.exclusion = .no ∧
  x.actualPeriod.first.stamp < (effective (transition x)).stamp ∧
   (effective (transition x)).stamp ≤ x.actualPeriod.last.stamp
def FederalProration (x : RateChange) (o : Option Computation) :=
  goodDates (transition x) ∧ match o with
  | none => ¬Changed x
  | some p =>
      let w := p.liability
      let newRate := if x.repealed then 0 else x.newTopPPM
      Changed x ∧ p.changeDay = effective (transition x) ∧ DaySplit false (transition x) w ∧
      p.highestReference = if x.highest ≠ .none ∧ x.oldTopPPM ≠ newRate ∧
          x.chapterReference ∧ ¬x.referenceImposesTax
        then some ⟨w.beforeDays*x.oldTopPPM+w.onOrAfterDays*newRate,w.beforeDays+w.onOrAfterDays⟩ else none
def usSplit (x : RateChange) :=
   if goodDates (transition x) then some (AccountingYear.change x) else none
theorem references_and_rate (x : RateChange) (r : Option Computation) :
    usSplit x = some r ↔ FederalProration x r := by
  have s (ok : goodDates (transition x)) : AccountingYear.mixed x ↔ Changed x := by
    simp [AccountingYear.mixed,goodDates,SmallFirm.spans,transition,Changed] at *;grind
  unfold usSplit FederalProration
  by_cases ok : goodDates (transition x)
  · cases r with
    | none => simp [ok,AccountingYear.change,←s ok]
    | some w =>
      cases w
      simp [ok,AccountingYear.change,AccountingYear.tax,AccountingYear.blended,←s ok,
         ←compute_for_entire_year,and_assoc];grind
  · simp [ok]
structure TwoYears where
    years : Years
    solelyRateChangeUnder23151e : Bool
    deriving Repr,ToJson,FromJson
def TwoRegimes (x : TwoYears) :=
  let y := x.years
  ¬x.solelyRateChangeUnder23151e ∧ y.lawAffectsThisCalculation ∧ ¬y.exceptionIncluding1fOr1i ∧
  y.fromDay.year+1 = y.throughDay.year ∧ (effective y).stamp = y.throughDay.year*10000+101 ∧
     y.fromDay.stamp < (effective y).stamp ∧ (effective y).stamp ≤ y.throughDay.stamp
def stateSplit (x : TwoYears) :=
    if goodDates x.years then some
       (if SmallFirm.spans true x.years && !x.solelyRateChangeUnder23151e
        then some (SmallFirm.weighted true x.years) else none)
    else none
def StateProration (x : TwoYears) (r : Option Weighted) :=
    goodDates x.years ∧ match r with
      | none => ¬TwoRegimes x
      | some w => TwoRegimes x ∧ DaySplit true x.years w
theorem two_calendar_years (x : TwoYears) (w : Option Weighted) :
    stateSplit x = some w ↔ StateProration x w := by
    have h (v : goodDates x.years) :
       (SmallFirm.spans true x.years && !x.solelyRateChangeUnder23151e) ↔ TwoRegimes x := by
      simp [goodDates,SmallFirm.spans,TwoRegimes] at *;grind
    by_cases ok : goodDates x.years
    · cases w <;> simp [stateSplit,StateProration,ok,←h ok,←compute_for_entire_year]
    · simp [stateSplit,StateProration,ok]
end TaxLaw.EnterpriseLaw
