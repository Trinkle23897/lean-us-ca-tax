import TaxLaw.SalesRefund
import TaxLaw.BusinessDays
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
variable {α β : Type}

def onFacts (run : α → β) := direct (fun _ => true) run
def asRule (r : Rule α β) :=
  checked r.trigger r.exception r.ordinary r.special (branch r) (fun _ _ => rfl)

structure Trader where
  quarterly : Bool
  averageMeasureAtSelectionCents : Nat
  designatedAndWrittenNoticeContinuing : Bool
  prepaidFuel6480 : Bool
  namedRetailFuelCents : Nat
  totalCents : Nat
  paysDMV6295 : Bool
  priorYearEligibleRetailMotorCentsExcludingSpecifiedRV : Nat
  priorYearTotalCents : Nat
  departmentGrantedDealerRelief : Bool
  deriving Repr, FromJson, ToJson
def reached (t : Trader) :=
  t.quarterly && t.designatedAndWrittenNoticeContinuing && t.averageMeasureAtSelectionCents ≥ 1700000
def fuelOut (t : Trader) := t.prepaidFuel6480 && 4*t.namedRetailFuelCents > 3*t.totalCents
def mayExcuse (t : Trader) := t.paysDMV6295 &&
  4*t.priorYearEligibleRetailMotorCentsExcludingSpecifiedRV > 3*t.priorYearTotalCents
def exception (t : Trader) := fuelOut t || (mayExcuse t && t.departmentGrantedDealerRelief)
def owing (t : Trader) := reached t && !exception t
def localQuarter : Article "CA:6470" :=
  ⟨onFacts (fun t : Trader => if t.quarterly then ["Part 1","Part 1.5","Part 1.6","Part 17 Art 2"] else [])⟩
def noFurther : Article "CA:6471.4" := ⟨onFacts fuelOut⟩
def autoDealer : Article "CA:6471.6" := ⟨onFacts mayExcuse⟩
def records : Article "CA:6474" :=
  ⟨direct (fun thresholdFor6471_5 : Bool => thresholdFor6471_5)
    (fun _ => ("May consider Part 1 returns and other information in or coming into board possession",1700000))⟩
def traderNotice : Article "CA:6479" :=
  ⟨onFacts (fun personalOrMailAndComplies6486 : Bool × Bool =>
    personalOrMailAndComplies6486.1 && personalOrMailAndComplies6486.2)⟩

theorem boundary75 (t : Trader)
    (f : 4*t.namedRetailFuelCents = 3*t.totalCents)
    (m : 4*t.priorYearEligibleRetailMotorCentsExcludingSpecifiedRV = 3*t.priorYearTotalCents) :
    owing t = reached t := by simp [owing,exception,fuelOut,mayExcuse,f,m]

structure Installment where
  entity : Trader
  monthOfSales : Date
  taxForMonthCents : Nat
  taxJune1To15Cents : Nat
  sameBusinessOrPredecessorThroughoutCorrespondingPriorQuarter : Bool
  priorReportedMeasureCents : Nat
  combinedSingleRatePartsPer100000 : Nat
  deriving Repr, FromJson, ToJson

def eligiblePeriod (x : Installment) := x.monthOfSales.valid && x.monthOfSales.month%3 != 0
def mayPeriod (x : Installment) := x.monthOfSales.month == 5
-- Least integral cents covering a fraction. The CLI rejects subcent installments.
def upper (n d : Nat) := (n+d-1)/d
def pastDivisor (x : Installment) := if mayPeriod x then 200000 else 300000
def actualNum (x : Installment) :=
  9*(x.taxForMonthCents + if mayPeriod x then x.taxJune1To15Cents else 0)
structure Ways where
  actual90Cents : Nat
  may135Cents : Option Nat
  correspondingQuarterCents : Option Nat
  deriving ToJson, Repr, DecidableEq
def ways (x : Installment) : Ways :=
  ⟨upper (actualNum x) 10,
    if mayPeriod x then some (upper (27*x.taxForMonthCents) 20) else none,
    if x.sameBusinessOrPredecessorThroughoutCorrespondingPriorQuarter then
      some (upper (x.priorReportedMeasureCents*x.combinedSingleRatePartsPer100000) (pastDivisor x)) else none⟩
def installments : Article "CA:6471" :=
  ⟨asRule ⟨(fun x : Installment => reached x.entity && eligiblePeriod x),
    (fun x => exception x.entity), fun x => some (ways x), fun _ => none⟩⟩
def advanceNominal (x : Installment) : Date :=
  ⟨x.monthOfSales.year,x.monthOfSales.month+1,24⟩
def by24 : Article "CA:6472" :=
  ⟨direct (fun p : Installment × Bool => !p.2 && eligiblePeriod p.1 && owing p.1.entity)
    (fun p => (advanceNominal p.1,"Report amount on prescribed form"))⟩
def applied : Article "CA:6473" :=
  ⟨onFacts (fun dueAndCents : Date × Nat => (quarterEnd dueAndCents.1,dueAndCents.2))⟩
theorem may_option (x : Installment) :
    ((ways x).may135Cents.isSome = true ↔ x.monthOfSales.month = 5) ∧
    ((ways x).correspondingQuarterCents.isSome = true ↔
      x.sameBusinessOrPredecessorThroughoutCorrespondingPriorQuarter = true) := by
  simp only [ways,mayPeriod]; grind
end TaxLaw.Merchants
