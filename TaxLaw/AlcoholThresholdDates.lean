import TaxLaw.MarketEntries
import TaxLaw.ThreeBeverageLevies

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure AlcoholCalendar where
  bill : DrinkTaxReturn
  action : California.Date
  precedingLiabilityCents : Nat
  expectedLiabilityCents : Nat
  currentBeforeCents : Nat
  unpaidBeforeCents : Nat
  grossClassPriorForEftCents : Nat
  septemberFirstHalfCents : Nat := 0
  immediate : Bool := false
  ordinaryImport : Bool := false
  otherCustomsCents : Nat := 0
  firstWarehouseOrZone : Bool := false
  verifiedExport : Bool := false
  fromPuertoRico : Bool := false
  closed : List California.Date := []
  deriving Repr, ToJson, FromJson
def alcoholPeriod (x : AlcoholCalendar) : DrinkTaxes.Period :=
  let dollars (n : Nat) := (n+99)/100
  ⟨dollars x.precedingLiabilityCents,dollars x.expectedLiabilityCents,
   dollars (x.currentBeforeCents+(drinkBill x.bill).initialTaxCents),
   x.grossClassPriorForEftCents/100,x.action,x.closed,true⟩
structure AlcoholDeadline where
  cadence : DrinkTaxes.Cadence
  due : California.Date
  electronic : Bool
  catchUp : Bool
  currentIncludingCatchupCents : Nat
  separateCatchup : Option (Nat × California.Date)
  safeHarborCents : Option Nat
  deriving Repr, DecidableEq, ToJson
def paidAlcoholDue (x : AlcoholCalendar) : Option AlcoholDeadline := do
  guard (x.action.valid2025 && x.closed.all California.Date.valid && x.unpaidBeforeCents ≤ x.currentBeforeCents)
  let a ← priceDrinks x.bill
  let p := alcoholPeriod x
  let eft := DrinkTaxes.eft p
  let freq := DrinkTaxes.frequency p
  let before := DrinkTaxes.frequency {p with actuallyDueToDateDollars := (x.currentBeforeCents+99)/100}
  let catchup := before != freq
  let safe := if x.immediate || !DrinkTaxes.sept p then none else
    some (if eft then (11*x.septemberFirstHalfCents+14)/15 else (2*x.septemberFirstHalfCents+2)/3)
  let due ← if x.immediate then some x.action else DrinkTaxes.adjusted p
  let unpaid := if catchup then x.unpaidBeforeCents else 0
  if x.immediate && unpaid > 0 then
    let next ← DrinkTaxes.adjusted p
    return ⟨freq,due,eft,catchup,a.initialTaxCents,some (unpaid,next),safe⟩
  return ⟨freq,due,eft,catchup,a.initialTaxCents+unpaid,none,safe⟩

def periodCrossing : AlcoholCalendar :=
  {bill := brewDuty,action := ⟨2025,9,25⟩, precedingLiabilityCents := 100000,
   expectedLiabilityCents := 100000,currentBeforeCents := 98051,unpaidBeforeCents := 98051,
   grossClassPriorForEftCents := 100000}
theorem one_cent_changes_alcohol_calendar :
    (paidAlcoholDue periodCrossing).map (fun a => (a.due,a.currentIncludingCatchupCents)) =
      some (⟨2025,10,14⟩,100001) ∧
    (paidAlcoholDue {periodCrossing with currentBeforeCents := 98050,unpaidBeforeCents := 98050}).map
      (·.cadence) = some .year := by decide +kernel

def alcoholMethodRows (x : AlcoholCalendar) : TradeRows :=
  let v := paidAlcoholDue x
  let due (b : Bool) := dateIf (b && v.isSome) ((v.map (·.due)).getD x.action)

  [[due (!x.ordinaryImport)],
   [traceIf x.ordinaryImport "Collect and deposit including 5688"],
   [checkIf true "6201(a)"],
   [checkIf true "5006(c)"],
   [checkIf true "5001(a)(4), (5), and (6)"]]

def periodicAlcoholTaxRows (x : AlcoholCalendar) : TradeRows :=
  let p := alcoholPeriod x
  let v := paidAlcoholDue x
  let freq := DrinkTaxes.frequency p
  let catchup := v.any (·.catchUp)
  let sept := DrinkTaxes.sept p
  let due (b : Bool) := dateIf (b && v.isSome) ((v.map (·.due)).getD x.action)

  List.flatten
    [[[due (!x.immediate)]],
     List.replicate 8 [due x.immediate],
     [[ratioIf x.ordinaryImport x.otherCustomsCents 100],
      [due (!x.ordinaryImport && !x.fromPuertoRico)],
      [due x.ordinaryImport],
      [due x.ordinaryImport],
      [due (x.firstWarehouseOrZone && !x.verifiedExport)],
      [traceIf x.firstWarehouseOrZone "Zone as single warehouse"],
      [due (x.verifiedExport && x.firstWarehouseOrZone)],
      [due x.fromPuertoRico],
      [due (freq == .quarter)],
      [due (freq == .year)],
      [due (catchup && freq == .twiceMonthly)],
      [due (catchup && freq == .quarter)],
      [countIf true x.action.quarter],
      [due sept],
      [ratioIf sept ((v.bind (·.safeHarborCents)).getD 0 : Nat) 100],
      [ratioIf sept ((v.bind (·.safeHarborCents)).getD 0 : Nat) 100],
      [due (!x.immediate)]],
     List.replicate 4 [traceIf (DrinkTaxes.eft p) "Electronic funds transfer, aggregate controlled group by tax class"]]

def alcoholScheduleCalcRule (k : String) (x : AlcoholCalendar) : Option (Resolution AlcoholDeadline) := do
  guard (["US:5007","US:5061"].contains k)
  let r ← paidAlcoholDue x
  return .onlyWhen true r r

theorem alcoholScheduleCalc_exact (k : String) (x : AlcoholCalendar) (r : AlcoholDeadline) :
    resolve (alcoholScheduleCalcRule k) x = some r ↔ permits (alcoholScheduleCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AlcoholScheduleQuestion where
  | alcoholMethod (facts : AlcoholCalendar)
  | periodicAlcoholTax (facts : AlcoholCalendar)
  deriving Repr, ToJson, FromJson

def alcoholSchedulePlan : AlcoholScheduleQuestion → Plan TradeEffect
  | .alcoholMethod x => ⟨"US:5007",alcoholMethodRows x⟩
  | .periodicAlcoholTax x => ⟨"US:5061",periodicAlcoholTaxRows x⟩

abbrev alcoholScheduleRule := readPlan alcoholSchedulePlan
theorem alcoholSchedule_cases (k : String) (x : AlcoholScheduleQuestion) (v : Judgments TradeEffect) :
    resolve (alcoholScheduleRule k) x = some v ↔ permits (alcoholScheduleRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
