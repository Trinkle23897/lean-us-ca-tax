import TaxLaw.ReviewEvidence
import TaxLaw.PetroleumTrustLevies
import TaxLaw.DomesticAndImportedSuperfund
import TaxLaw.FuelComplianceAssessments

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open BusinessCreditsLaw (PetroleumBill EnvironmentalCase)

inductive ExciseRegion where
  | state | dc | puertoRico | possession | northernMarianas | pacificTrustTerritory
  | usForeignTradeZone
  | offshore (seabedOrSubsoil adjacentUSOrPossession exclusiveUSResourceRights : Bool)
  | elsewhere
  deriving Repr, ToJson, FromJson

def domesticExcise : ExciseRegion → Bool
  | .elsewhere => false
  | .offshore seabed adjacent rights => seabed && adjacent && rights
  | _ => true

inductive PetroleumClass where
  | oil | condensate | naturalGasoline | otherPetroleum | outside
  deriving DecidableEq, Repr, ToJson, FromJson

def isCrude (p : PetroleumClass) :=
  p == .oil || p == .condensate || p == .naturalGasoline

structure OilCoverage where
  bill : PetroleumBill
  material : PetroleumClass
  eventPlace : ExciseRegion
  producedAtWell : Option ExciseRegion
  deriving Repr, ToJson, FromJson

def coveredOil (x : OilCoverage) : Option Bool := do
  if !domesticExcise x.eventPlace then return false
  match x.bill.event with
  | .outside => return false
  | .usEntry => return x.material != .outside
  | .usRefinery => return isCrude x.material
  | .naturalGasolineProduced => return x.material == .naturalGasoline
  | .domesticUse | .domesticExport =>
    if !isCrude x.material then return false
    return domesticExcise (← x.producedAtWell)

def petroleumScope (x : OilCoverage) : List (Norm Effect) :=
  let category := coveredOil x
  let domestic := domesticExcise x.eventPlace
  let due := BusinessCreditsLaw.refineryAccount x.bill
  let applies := category == some true
  [clause True False (.finding "Crude oil" (isCrude x.material)),
   clause True False (.finding "Petroleum product" (x.material != .outside)),
   clause True False (.finding "Statutory United States" domestic),
   clause x.producedAtWell.isSome False (.finding "Domestic crude oil"
     (isCrude x.material && x.producedAtWell.any domesticExcise)),
   clause category.isSome False (.finding "Material and geographic requirements met" applies),
   clause category.isNone False (.missing "Producing well's location."),
   clause (applies && due.isNone) False (.missing "Applicable rate year and reconciled petroleum bill."),
   clause (applies && due.isSome) False
     (.ratio ((due.map (·.collectedCentsTimes42)).getD 0) 4200)]

def originalOil : OilCoverage := ⟨BusinessCreditsLaw.oilWithReturn,.condensate,.state,none⟩
def oilSupplement : Rule := rule petroleumScope originalOil

theorem jurisdictions_and_product_classes :
    coveredOil originalOil = some true ∧
    coveredOil {originalOil with material := .otherPetroleum} = some false ∧
    coveredOil {originalOil with
      material := .otherPetroleum
      eventPlace := .usForeignTradeZone
      bill := {originalOil.bill with event := .usEntry}} = some true ∧
    coveredOil {originalOil with bill := {originalOil.bill with event := .domesticUse}} = none ∧
    domesticExcise (.offshore true true false) = false ∧
    domesticExcise (.offshore true true true) = true := by decide +kernel

def coveredChemicalWeight (place : ExciseRegion) (x : EnvironmentalCase) :=
  let c := x.chemical
  let listed := BusinessCreditsLaw.centsPerShortTon c.substance > 0
  let gases := c.substance == .methane || c.substance == .butane
  let definition := listed && c.producedOrEnteredUS && domesticExcise place &&
     !(c.substance == .xylene && c.separatedXyleneNoBorder) && (!gases || c.butaneMethaneNonfuelUse)
  if definition then c.poundsOrGasEquivalent-c.fromCoalPounds else 0

def chemicalScope (facts : ExciseRegion × EnvironmentalCase) : List (Norm Effect) :=
  let (region,x) := facts
  let valid := x.eventDay.valid && x.chemical.fromCoalPounds <= x.chemical.poundsOrGasEquivalent
  let domestic := domesticExcise region
  let weight := coveredChemicalWeight region x
  [clause True False (.finding "Statutory United States" domestic),
   clause (!valid) False (.missing "Date or consistent total and excluded pounds."),
   clause valid False (.units "taxable chemical weight in pounds under section 4662(a)-(b)" weight),
   clause (valid && weight > 0) False
     (.ratio (BusinessCreditsLaw.chemicalDue2000 x) 200000),
   clause valid False (.reference "US:4672/a")]

def chemicalSupplement : Rule := rule chemicalScope (.state,BusinessCreditsLaw.metalShipment)

theorem geographic_and_weight_limits :
    let q := BusinessCreditsLaw.metalShipment
    coveredChemicalWeight .elsewhere q = 0 ∧
    coveredChemicalWeight .usForeignTradeZone q = 1000 ∧
    coveredChemicalWeight .possession {q with chemical := {q.chemical with fromCoalPounds := 600}} = 400 :=
  by decide +kernel

structure FuelNotice where
  day : California.Date
  diesel : Bool
  dyed : Bool
  sellerToConsumer : Bool
  prescribedNoticePosted : Bool
  terminalOperator : Bool
  exempt4041a1OtherThanPriorTax : Bool
  train : Bool
  bus4041a1CiiiII : Bool
  aircraft : Bool
  use6421e2C : Bool
  saleOrHoldingForSale : Bool
  sellerKnowsUse : Bool
  useOrHoldingForUse : Bool
  userKnowsDyed : Bool
  gallons : Nat
  priorPenalties : Nat
  deriving Repr, ToJson, FromJson

def exemptFuelUse (q : FuelNotice) :=
  (q.exempt4041a1OtherThanPriorTax || q.train || q.bus4041a1CiiiII) &&
    !q.use6421e2C && !(!q.diesel && q.aircraft)

def fuelNoticeDue (q : FuelNotice) :=
  q.day.valid && q.dyed && q.sellerToConsumer && q.day.stamp >= (if q.diesel then 19940101 else 19980701)

-- Knowledge includes reason to know. Assess section 6715(a)(1) and (2)
-- for one event, before tax and any other independent violation.
def taxableFuelUsePenalty (q : FuelNotice) :=
  let presumed := fuelNoticeDue q && !q.prescribedNoticePosted
  let covered := (q.saleOrHoldingForSale && (q.sellerKnowsUse || presumed)) ||
    (q.useOrHoldingForUse && q.userKnowsDyed)
  if q.dyed && !exemptFuelUse q && covered then Preparers.fuelDollars false q.priorPenalties q.gallons else 0

def labelAndPenalty (q : FuelNotice) : List (Norm Effect) :=
  let due := fuelNoticeDue q
  [clause True False (.duty "Treasury prescribes conspicuous delivery-facility notice rules."),
   clause due False (.duty "Seller posts legible, conspicuous prescribed fuel, nontaxable-use and penalty notice."),
   clause (q.terminalOperator && q.dyed) False (.reference "26 CFR 48.4101-1(h)(3)"),
   clause due q.prescribedNoticePosted (.finding "Presumed seller knowledge under section 6715" true),
   clause True False (.finding "Nontaxable use under section 4082(b)" (exemptFuelUse q)),
   clause q.day.valid2025 False (.units "section 6715 sale or use penalty dollars" (taxableFuelUsePenalty q)),
   clause (!q.day.valid2025) False (.missing "2025 event date for current penalty schedule.")]

def dyedFuelUse (train : Bool) : FuelNotice :=
  ⟨⟨2025,3,1⟩,true,true,false,false,train,false,train,false,false,false,false,false,true,true,
    if train then 1000 else 201,if train then 0 else 1⟩
def deliveryNotice (train : Bool) : Rule := rule labelAndPenalty (dyedFuelUse train)

theorem fuel_uses_and_exception :
    taxableFuelUsePenalty (dyedFuelUse true) = 0 ∧ taxableFuelUsePenalty (dyedFuelUse false) = 2010 ∧
    exemptFuelUse {dyedFuelUse false with diesel := false, aircraft := true, exempt4041a1OtherThanPriorTax := true} = false ∧
    fuelNoticeDue {dyedFuelUse false with sellerToConsumer := true} = true := by decide +kernel
end TaxLaw.ReviewCorporate
