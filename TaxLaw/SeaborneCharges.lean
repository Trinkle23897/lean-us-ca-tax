import TaxLaw.MarketEntries
import TaxLaw.ShippingTaxes

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

namespace ShipTaxInstances
deriving instance Repr, ToJson, FromJson for SpecialExcise.Sea
end ShipTaxInstances

inductive IslandRoute where
  | ordinary | fromMainlandForOffshoreUse | fromOffshoreForDomesticUse | withinSameIsland
  | usFlagPassengersLimitedAlaskaOrHawaii
  deriving Repr, BEq, ToJson, FromJson
inductive CommercialLoad where
  | goods | paidPassengers | storesOrEquipment | unlandedCatch
  deriving Repr, BEq, ToJson, FromJson
structure HarborCargo where
  customsValueOrFare : Nat
  kind : CommercialLoad
  enteringUS : Bool
  portAtLoading : Bool
  portAtUnloading : Bool
  publicDomesticExcludingInland : Bool := true
  federallyFundedSince1977 : Bool := true
  deauthorizedBefore1985 : Bool := false
  columbiaPositionEligible : Option Bool := none
  forHire : Bool := true
  operatorsBusiness : Bool := false
  dailyPassengerFerryDomesticOrContiguous : Bool := false
  route : IslandRoute := .ordinary
  alaskaCrude : Bool := false
  taxedUnder4042 : Bool := false
  exported : Bool := false
  federalOwner : Bool := false
  withinPortOnly : Bool := false
  alreadyPaidSameVessel : Bool := false
  alreadyPaidSingleBillIslandRelay : Bool := false
  certifiedOverseasAid : Bool := false
  regulatoryException : Bool := false
  deriving Repr, ToJson, FromJson

def validPort (x : HarborCargo) :=
  (x.portAtLoading || x.portAtUnloading) && x.publicDomesticExcludingInland &&
    x.federallyFundedSince1977 && !x.deauthorizedBefore1985 && x.columbiaPositionEligible.getD true
def vesselCommerce (x : HarborCargo) :=
  (x.forHire || x.operatorsBusiness) && !x.dailyPassengerFerryDomesticOrContiguous
def commercialCargo (x : HarborCargo) := x.kind == .goods || x.kind == .paidPassengers
def islandExempt (x : HarborCargo) := !x.alaskaCrude && x.route != .ordinary
def portExempt (x : HarborCargo) :=
  islandExempt x || x.taxedUnder4042 || x.federalOwner || x.withinPortOnly ||
    x.alreadyPaidSameVessel || (x.alreadyPaidSingleBillIslandRelay && !x.alaskaCrude) ||
    x.certifiedOverseasAid || x.regulatoryException
def portBase800 (x : HarborCargo) :=
  SpecialExcise.portDuty x.customsValueOrFare (validPort x && vesselCommerce x && commercialCargo x)
    x.exported (portExempt x)
def harborFeeRows (x : HarborCargo) : TradeRows :=
  let charge := portBase800 x
  let tax (b : Bool) := ratioIf b charge 800

  List.flatten
    [List.replicate 3 [tax true],
     [[tax x.enteringUS],
      [tax (!x.enteringUS)],
      [traceIf (charge > 0) "Imposed at unloading unless otherwise prescribed"]]]

def coveredPortRows (x : HarborCargo) : TradeRows :=
  let port := validPort x
  let cargo := commercialCargo x
  let exempt (b : Bool) := valueIf b 0
  let ship := vesselCommerce x
  let use := port && ship && cargo
  let base (b : Bool) := valueIf b x.customsValueOrFare
  let island (k : IslandRoute) := exempt (islandExempt x && x.route == k)

  List.flatten
    [[[base use],
      [base use],
      [base (use && x.portAtLoading)],
      [base (use && x.portAtUnloading)],
      [base use]],
     List.replicate 3 [traceIf port "Covered domestic port"],
     [[exempt (!x.federallyFundedSince1977 || x.deauthorizedBefore1985)],
      [exempt (x.columbiaPositionEligible == some false)],
      [base cargo],
      [exempt (!cargo)],
      [exempt (x.kind == .storesOrEquipment)],
      [exempt (x.kind == .unlandedCatch)],
      [base ship],
      [base (ship && x.forHire)],
      [base (ship && x.operatorsBusiness)],
      [exempt x.dailyPassengerFerryDomesticOrContiguous],
      [exempt x.dailyPassengerFerryDomesticOrContiguous],
      [base (x.kind == .goods)],
      [base (x.kind == .paidPassengers)],
      [exempt (islandExempt x)],
      [island .fromMainlandForOffshoreUse],
      [island .fromOffshoreForDomesticUse],
      [exempt (islandExempt x && x.portAtUnloading)],
      [island .withinSameIsland, island .usFlagPassengersLimitedAlaskaOrHawaii],
      [base x.alaskaCrude],
      [checkIf (islandExempt x) "Continental mainland definition"],
      [exempt x.taxedUnder4042],
      [exempt x.exported],
      [exempt x.federalOwner]],
     List.replicate 3 [traceIf use "Administer as customs duty"],
     [[exempt x.alreadyPaidSameVessel],
      [exempt x.alreadyPaidSameVessel],
      [exempt x.withinPortOnly],
      [exempt (x.alreadyPaidSingleBillIslandRelay && !x.alaskaCrude)],
      [exempt x.certifiedOverseasAid]],
     List.replicate 3 [checkIf use "Customs collection and bond rules"],
     [[exempt x.regulatoryException],
      [checkIf use "Remission, mitigation, compromise"]]]

def cruiseCharge (x : SpecialExcise.Sea) :=
  if SpecialExcise.cruise x then 3*x.passengersOnceOnly else 0
def cruiseFareRows (x : SpecialExcise.Sea) : TradeRows :=
  [[valueIf true (cruiseCharge x)],[traceIf (SpecialExcise.cruise x) "Voyage provider pays"],
   [countIf (SpecialExcise.cruise x) x.passengersOnceOnly]]
def voyageClassRows (x : SpecialExcise.Sea) : TradeRows :=
  let q := SpecialExcise.cruise x

  [[valueIf q (cruiseCharge x)],
   [valueIf q (cruiseCharge x)],
   [traceIf (q && x.berths > 16 && x.overnight) "Overnight passenger voyage"],
   [traceIf (q && x.gamingBeyondWaters) "Gambling voyage"],
   [valueIf (x.publicVessel || !x.usEmbarkOrDisembark) 0],
   [valueIf (x.berths > 16 && x.betweenDomesticPorts && x.minutes < 720) 0],
   [countIf (x.berths > 16) x.berths]]

structure ShipCharges where
  cargo : List HarborCargo
  voyages : List SpecialExcise.Sea
  deriving Repr, ToJson, FromJson

def assessShip (x : ShipCharges) : Option Nat :=
  some (((x.cargo.map portBase800).sum + 4)/8 + 100*(x.voyages.map cruiseCharge).sum)
def cargoExample : HarborCargo :=
  {customsValueOrFare := 8000, kind := .paidPassengers, enteringUS := false,portAtLoading := true,portAtUnloading := true}
def sailHours (minutes : Nat) : SpecialExcise.Sea :=
  ⟨true,false,true,17,true,false,true,minutes,20⟩
def oceanCharges : ShipCharges := ⟨[cargoExample],[sailHours 720]⟩
theorem voyage_ends_at_twelve_hours :
    cruiseCharge (sailHours 719) = 0 ∧ assessShip oceanCharges = some 7000 := by decide +kernel

def harborAndVoyageCalcRule (k : String) (x : ShipCharges) : Option (Resolution Nat) := do
  guard (["US:4461","US:4462","US:4471","US:4472"].contains k)
  let r ← assessShip x
  return .onlyWhen true r r

theorem harborAndVoyageCalc_exact (k : String) (x : ShipCharges) (r : Nat) :
    resolve (harborAndVoyageCalcRule k) x = some r ↔ permits (harborAndVoyageCalcRule k) x r :=
  prescribed_effect _ _ _

inductive MarineExciseIssue where
  | harborFee (facts : HarborCargo)
  | coveredPort (facts : HarborCargo)
  | cruiseFare (facts : SpecialExcise.Sea)
  | voyageClass (facts : SpecialExcise.Sea)
  deriving Repr, ToJson, FromJson

def harborAndVoyagePlan : MarineExciseIssue → Plan TradeEffect
  | .harborFee x => ⟨"US:4461",harborFeeRows x⟩
  | .coveredPort x => ⟨"US:4462",coveredPortRows x⟩
  | .cruiseFare x => ⟨"US:4471",cruiseFareRows x⟩
  | .voyageClass x => ⟨"US:4472",voyageClassRows x⟩

abbrev harborAndVoyageRule := readPlan harborAndVoyagePlan
theorem harborAndVoyage_cases (k : String) (x : MarineExciseIssue) (v : Judgments TradeEffect) :
    resolve (harborAndVoyageRule k) x = some v ↔ permits (harborAndVoyageRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
