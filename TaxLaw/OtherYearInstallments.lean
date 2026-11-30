import TaxLaw.CompanyPeriodFindings

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Ordinary tax years based on an established 12-calendar-month
-- period. Treasury Reg. §1.6655-5 supplies the date changes for
-- initial short years or early termination. Holiday lists are
-- jurisdiction- and location-specific.
structure CompanyFilingSpan where
  normalOpening : Date
  actualOpening : Date
  actualClose : Date
  relevantHolidays : List Date
  ordinaryFiscalOrShortYearVerified : Bool
  deriving Repr, FromJson, ToJson
def monthFifteenth (s : Date) (after : Nat) :=
  Procedure.months {s with day := 15} after
def calendarMonthsCovered (t : CompanyFilingSpan) :=
  ((List.range 12).filter fun k =>
    let a := Procedure.months t.normalOpening k
    let b := Procedure.months a 1
    t.actualOpening.stamp ≤ a.stamp && civilDay b ≤ civilDay t.actualClose + 1).length
def spanVerified (t : CompanyFilingSpan) :=
  t.ordinaryFiscalOrShortYearVerified && t.normalOpening.valid && t.normalOpening.day == 1 &&
    t.actualOpening.valid2025 && t.actualClose.valid &&
    t.normalOpening.stamp ≤ t.actualOpening.stamp && t.actualOpening.stamp ≤ t.actualClose.stamp &&
    t.actualClose.stamp < (Procedure.months t.normalOpening 12).stamp &&
    t.relevantHolidays.all (·.valid)
def calendarDueSlots (t : CompanyFilingSpan) (k : Advance.Entity) :=
  quarterNumbers.map (fun i => monthFifteenth t.normalOpening (Advance.part (Advance.dueMonths k) i - 1))
def slotsThroughClose (t : CompanyFilingSpan) (k : Advance.Entity) : List Date :=
  let fromDay := monthFifteenth t.actualOpening 3
  let slots := (calendarDueSlots t k).filter (fun d => d.stamp ≥ fromDay.stamp)
  let before := slots.filter (fun d => d.stamp ≤ t.actualClose.stamp)
  let later := slots.find? (fun d => t.actualClose.stamp < d.stamp)
  match later with
  | none => before
  | some due =>
    let finalDay := if civilDay due ≤ civilDay t.actualClose + 30 then monthFifteenth t.actualClose 2 else due
    before ++ [finalDay]
structure OtherYearDates where
  completedMonths : Nat
  nominal : List Date
  timely : List Date
  endOfPenalty : Date
  deriving Repr, ToJson, DecidableEq
def otherYearDates (span : CompanyFilingSpan) (kind : Advance.Entity) (tax : Nat) : Option OtherYearDates := do
  guard (spanVerified span)
  let months := calendarMonthsCovered span
  let due := if months < 4 || tax < 500 then [] else slotsThroughClose span kind
  let timely ← due.mapM (fun d => Returns.following d span.relevantHolidays)
  let after := if kind == .ordinary && span.actualClose.month == 6 then 3 else Advance.closingMonth false kind
  return ⟨months,due,timely,monthFifteenth span.actualClose after⟩

-- Uniform division under the regular method. The prior full-year
-- amount is prorated by complete calendar months. Carry the exact
-- fractions, including a possible second-installment catch-up.
def ordinarySpanShare (d : OtherYearDates) (history : Advance.Past) (tax : Nat) (i : Nat) :
    Option (Nat × Nat) := do
  let count := d.nominal.length
  guard (i < count && completePriorTests false history)
  let total := 12*tax
  let smaller := if Advance.priorAllowed history then min total (history.annualLiability*d.completedMonths) else total
  let large := Advance.large false history
  guard (!large || count > 1 || smaller == total)
  let n := if !large || i == 0 then smaller else if i == 1 then total+total-smaller else total
  return (n,12*count)
def earlyEnding (month day : Nat) : CompanyFilingSpan :=
  ⟨⟨2025,1,1⟩,⟨2025,1,1⟩,⟨2025,month,day⟩,[],true⟩
def shortEnding (month day : Nat) := otherYearDates (earlyEnding month day) .ordinary 6000
set_option maxRecDepth 100000 in
theorem short_termination_boundaries :
    (shortEnding 4 29).map (·.nominal.length) = some 0 ∧
    (shortEnding 4 30).map (·.nominal.length) = some 2 ∧
    (shortEnding 8 15).bind (fun p => p.nominal[2]?) = some ⟨2025,9,15⟩ ∧
    (shortEnding 8 16).bind (fun p => p.nominal[2]?) = some ⟨2025,10,15⟩ ∧
    (shortEnding 6 30).map (·.endOfPenalty) = some ⟨2025,9,15⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
