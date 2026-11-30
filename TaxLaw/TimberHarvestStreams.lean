import TaxLaw.IncomeFromRestrictedProperty
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

structure HarvestIncome where
  volume : Nat
  immediatePerUnit : Nat
  otherProductsAndCompatibleIncome : Nat
  expenses : List (EstateOutlay × Nat)
  recreationGross : Nat
  recreationExpenses : List (EstateOutlay × Nat)
  deriving Repr, ToJson, FromJson
def harvestNet (recreation : Bool) (x : HarvestIncome) : Rat :=
  let extra := if recreation then (x.recreationGross : Rat)-eligibleExpenses x.recreationExpenses else 0
  (x.volume*x.immediatePerUnit+x.otherProductsAndCompatibleIncome : Nat)+extra-eligibleExpenses x.expenses
inductive HarvestStream where
  | perpetual (everyYears : Nat) (net : HarvestIncome)
  | fixed (schedule : List (Nat × HarvestIncome))
  deriving Repr, ToJson, FromJson
def discountedTimber (recreation : Bool) (rateBps : Rat) (k : HarvestStream) : Option Rat := do
  guard (rateBps>0)
  let factor := 1+rateBps/10000
  match k with
  | .perpetual years unit =>
    guard (years>0)
    return harvestNet recreation unit / (factor^years-1)
  | .fixed schedule =>
    return (schedule.map (fun (afterYears,unit) => harvestNet recreation unit / factor^afterYears)).sum
structure OpenTimber where
  title : LandInstrument
  commercialTimber : Bool
  acresTimes100 : Nat
  septemberYieldsBp : List Nat
  landRiskBp : Nat
  estimatedTaxRateBp : Nat
  assessmentRatioBp : Nat
  recreationActualOrRebutted : Bool
  proceeds : List HarvestStream
  -- Rule 53(f) uses comparative market values only for allocation within an exempt-timber unit.
  exemptTimberAndTotalMarket : Option (Nat × Nat)
  deriving Repr, ToJson, FromJson
def timberUnitBase (x : OpenTimber) : Option (Rat × Rat) := do
  guard (x.commercialTimber && openLandForLien x.title && !identifiedHabitat x.title.use)
  let base ← interestForEstate false x.title.lien.year x.septemberYieldsBp
  let simple := (base : Rat)+x.landRiskBp
  let complete := simple+(x.estimatedTaxRateBp : Rat)*x.assessmentRatioBp/10000
  guard (complete>0)
  return (simple,complete)
def forestCashValue (x : OpenTimber) : Option Rat := do
  let (base,all) ← timberUnitBase x
  let minLand := (2*x.acresTimes100 : Nat)*10000/all
  let rate := if x.exemptTimberAndTotalMarket.isSome then base else all
  let pv ← x.proceeds.mapM (discountedTimber x.recreationActualOrRebutted rate)
  match x.exemptTimberAndTotalMarket with
  | none => return max minLand pv.sum
  | some (trees,market) =>
    guard (market>0 && market≥trees && base>0)
    let taxable := pv.sum * (market-trees : Nat)/market * base/all
    return max minLand taxable
def timberRightsRows (src : String) (x : OpenTimber) : Plan RegionalEffect :=
  let applicable := x.commercialTimber && openLandForLien x.title && !identifiedHabitat x.title.use
  let land := forestCashValue x
  ⟨src,[regionalRow applicable "Use prudent harvest and permitted-use net streams. Exclude comparable land prices. Apply assessment ratio." ++
      optionPrice applicable (land.map (fun v => v*x.assessmentRatioBp/10000)) ++
      seek (applicable && land.isNone) "Verify harvest intervals, capitalization rate and exempt allocation.",
    regionalRow applicable "Annual income floor protected against timber exemption." ++
      regionalAmount applicable (2*x.acresTimes100),
    regionalRow (applicable && !x.recreationActualOrRebutted) "Recreation presumptively excluded."]⟩
def forestExample : OpenTimber :=
  ⟨restrictedSite (.williamson true),true,10000,[],100,100,10000,false,
    [.perpetual 1 ⟨4,5000,10000,[],25000,[]⟩],none⟩
theorem exempt_tree_floor :
    forestCashValue forestExample = some 600000 ∧
    forestCashValue {forestExample with exemptTimberAndTotalMarket := some (340,500)} = some 400000 ∧
    forestCashValue {forestExample with recreationActualOrRebutted := true} = some 1100000 := by decide +kernel
end TaxLaw.StateProcedureLaw
