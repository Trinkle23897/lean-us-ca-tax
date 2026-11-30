import TaxLaw.EarningsAndGroupTax
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Division Flight aircraft validShare)
open California.Enterprise (Factor singleSales)
deriving instance DecidableEq for Factor
deriving instance Repr,ToJson,FromJson for Division,Flight

inductive SeaAirEdition where
  | priorLawWithoutInference | outsideEvenBeyondOtherJurisdiction
  deriving Repr,DecidableEq,ToJson

def transportYear (year : Nat) :=
  if year≥1957 then SeaAirEdition.outsideEvenBeyondOtherJurisdiction else .priorLawWithoutInference

theorem transport_amendment (year : Nat) (v : SeaAirEdition) :
   some (transportYear year)=some v ↔
   (year≤1956 ∧ v=.priorLawWithoutInference) ∨
   (1956<year ∧ v=.outsideEvenBeyondOtherJurisdiction) := by
  simp [transportYear];grind

/-- Income after article 2, before removing the specified offshore
    transportation component still in this amount. Disclosure does
    not depend on the outcome of the reapportionment. -/
def dividedSource (x : Division) :=
  (if x.insideOutsideSource then
    some (x.properlyDividedIncomeBeforeRemovingOffshoreTransport-x.offshoreSeaOrAir) else none,
   x.boardReapportioned && x.writtenRequest)

theorem tax_base_and_disclosure (x : Division) (v : Option Int × Bool) :
   some (dividedSource x)=some v ↔
    (v.2 ↔ x.boardReapportioned ∧ x.writtenRequest) ∧
    ((¬x.insideOutsideSource ∧ v.1=none) ∨
     (x.insideOutsideSource ∧ v.1=some (x.properlyDividedIncomeBeforeRemovingOffshoreTransport-x.offshoreSeaOrAir))) := by
  obtain ⟨a,b⟩ := v
  simp only [dividedSource,Option.some.injEq,Prod.mk.injEq]
  rw [Bool.eq_iff_iff (b:=b)]
  cases x.insideOutsideSource <;> simp <;> grind

structure LocalGroup where
  count : Nat
  onlyCalifornia : Bool
  wouldHaveToCombineOutside : Bool
  deriving Repr,ToJson,FromJson

def permitLocalGroup (x : LocalGroup) :=
  x.count≥2 && x.onlyCalifornia && x.wouldHaveToCombineOutside

theorem domestic_option (x : LocalGroup) (v : Bool) :
   some (permitLocalGroup x)=some v ↔
    (v ↔ x.onlyCalifornia ∧ x.wouldHaveToCombineOutside ∧ 2≤x.count) := by
  rw [Option.some.injEq,Bool.eq_iff_iff];simp [permitLocalGroup];grind

structure AircraftYear where
  facts : Flight
  annualAvailable : Bool
  usingAnnual : Bool
  periodsDesignated : Bool
  boardPermission : Bool
  deriving Repr,ToJson,FromJson

def statsOk (x : AircraftYear) :=
  if x.annualAvailable then x.usingAnnual else (!x.usingAnnual && x.periodsDesignated && x.boardPermission)

def flightValue (x : AircraftYear) : Option (Nat × Nat) :=
  let a := x.facts
  if statsOk x && a.coveredAircraft && a.annualOrApprovedRepresentative &&
     validShare a.timeAirAndGround && validShare a.arrivalsDepartures then
    let r := aircraft a.timeAirAndGround a.arrivalsDepartures
    some ⟨a.value25130*r.here,r.total⟩
  else none

theorem time_and_stops (x : AircraftYear) (v : Nat × Nat) :
  flightValue x=some v ↔
   let a := x.facts
   let t := a.timeAirAndGround
   let s := a.arrivalsDepartures
   ((x.annualAvailable ∧ x.usingAnnual) ∨
     (¬x.annualAvailable ∧ ¬x.usingAnnual ∧ x.periodsDesignated ∧ x.boardPermission)) ∧
   a.coveredAircraft ∧ a.annualOrApprovedRepresentative ∧ validShare t ∧ validShare s ∧
   v=⟨a.value25130*(3*t.here*s.total+s.here*t.total),4*t.total*s.total⟩ := by
  cases h : x.annualAvailable <;> simp [flightValue,statsOk,aircraft,h,and_assoc] <;> grind
end TaxLaw.CompanyGroupLaw
