import TaxLaw.ResidenceClock
namespace TaxLaw.Rebuilding
open Lean
open California

structure Limits where
  monthsSinceLast121Exclusion : Nat
  peaceCorpsMonthsWithinActualFiveYears : Nat
  deriving Repr, ToJson, FromJson

structure History where
  before : Personal.Input
  bought : Date
  sold : Date
  periods : List Period
  head : Limits
  spouse : Option Limits
  reasonToSell : Evidence
  via1031 : Bool
  federalElectionOut : Bool
  section877Applies : Bool
  gross : Nat
  expenses : Nat
  federal : Home.Basis
  california : Home.Basis
  disjointChronologyAndHomeStatusConfirmed : Bool
  standardHomeGainOnlyWithNormalDepreciationAndSameAMTBasis : Bool
  deriving Repr, ToJson, FromJson

def historySupported (x : History) :=
  let spans := x.periods
  let back := spans.reverse
  let joint := x.spouse.isSome
  let filing := x.before.base.household.filing
  x.bought.valid && x.sold.valid2025 && x.bought.day == 1 && x.sold.day == 1 &&
  ((filing == .mfj && joint) || (filing == .single && !joint)) &&
  x.disjointChronologyAndHomeStatusConfirmed &&
  x.standardHomeGainOnlyWithNormalDepreciationAndSameAMTBasis &&
  x.before.investment.isNone && x.before.casualties?.isNone &&
  ISO.afterMonths x.bought (time spans) == x.sold && spans.any used &&
  frozen back ≤ 120 && time (spans.filter exemptDuty) ≤ 120 &&
  time (spans.filter Period.temporaryForQualifiedReason) ≤ 24 &&
  spans.all (fun p => p.duration > 0 && (!p.spousePrimary || joint) &&
    (!(suspended p) || (!used p && !p.temporaryForQualifiedReason))) &&
  (x.head :: x.spouse.toList).all (fun h => h.peaceCorpsMonthsWithinActualFiveYears ≤ 60) &&
  x.federal.allowedDepreciationAfterMay061997 == x.california.allowedDepreciationAfterMay061997

def qualifyPerson (limits : Limits) (c : Home.Cause) (use : Nat) : Home.Occupant :=
  ⟨use,use,false,0,limits.monthsSinceLast121Exclusion,limits.peaceCorpsMonthsWithinActualFiveYears,c⟩

def clock (x : History) := (look x.bought x.periods.reverse (time x.periods) 60 false).reverse

def compose (x : History) (r : Home.Cause) (w : List Window) : Home.Sale :=
  let own := min 60 (time x.periods)
  let a := (w.map Window.headUse).sum
  let b := (w.map Window.partnerUse).sum
  ⟨x.sold,x.bought,x.via1031,x.federalElectionOut,x.section877Applies,own,qualifyPerson x.head r a,
    x.spouse.map (fun y => qualifyPerson y r b),none,ownership x.bought x.sold w,
    x.gross,x.expenses,x.federal,x.california⟩

structure HouseReturn where
  timeline : List Window
  monthsIncluded : Nat
  primaryUseMonths : Nat
  partnerMonths : Option Nat
  reducedExclusionCause : Home.Cause
  ownershipDays : Nat
  ineligibleDays : Nat
  sale : Home.Amounts
  owner : Personal.Output
  deriving Repr, ToJson

def saleFromHistory (x : History) : Except String HouseReturn := do
  if !historySupported x then
    throw "Review chronology, complete calendar months, continuous title, duty, spouse, and other taxes."
  let some why := reason x.reasonToSell | throw "Supply a determination of the primary reason outside the safe harbor."
  let w := clock x
  let s := compose x why w
  let (sale,newOwner) ← Home.includeSale x.before s
  let taxes ← Personal.calculate newOwner
  return ⟨w,(w.map Window.countedMonths).sum,s.head.livedMonths,s.spouse.map Home.Occupant.livedMonths,
    why,s.periods.total,Home.nonqualified s.periods,sale,taxes⟩

theorem actual_budget (x : History) (allowed : historySupported x) :
    ((clock x).map Window.countedMonths).sum ≤ 180 := by
  have k : frozen x.periods.reverse ≤ 120 := by simp [historySupported] at allowed; grind
  simp [clock,clock_reported,(at_most_fifteen _ k).1]

theorem decision_open (x : History) (h : reason x.reasonToSell = none) :
    (saleFromHistory x).toOption = none := by
  cases u : historySupported x <;> simp [saleFromHistory,h,u] <;> rfl

theorem allowed_gain (x : History) (state : Bool) (r : Home.Cause) :
    let h := compose x r (clock x)
    let a := Home.compute h state
    a.depreciationGain+a.nonqualifyingGain ≤ a.recognized ∧
    a.excluded+a.recognized = a.gain ∧
    a.excluded = min a.limit (a.gain-a.depreciationGain-a.nonqualifyingGain) := by
  have t := Home.order_and_balance (compose x r (clock x)) state
  refine ⟨t.1,?_,rfl⟩
  dsimp only at *; omega
end TaxLaw.Rebuilding
