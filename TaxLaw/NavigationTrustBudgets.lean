import TaxLaw.MarketEntries
import TaxLaw.RoadAccountAllocations

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive AirExpense where
  | airport | traffic | navigation | communications | support | overhead | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive BoatingPurpose where
  | restoration | highwayEquity | coastalWetlands | priorSafety | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PortUse where
  | maintenance | toll | administration | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure FlightTreasury where
  road : RoadLedger
  tax4041c : Nat
  tax4043 : Nat
  taxAir : Nat
  tax4081C : Nat
  penalty47107 : Nat
  authorizedSupplement : Nat
  expense : Nat
  fuelRefund6420To6427 : Nat
  fuelCredit34 : Nat
  relatedFuelDeposits : Nat
  estimateFuelCredit : Nat
  carrierTaxRefund : Nat
  diversionGranted : Nat
  grantFourteenB : Bool
  authorizedObligation : Bool
  stopAirport : Bool
  liquidatedCoveredAirportDate : Option California.Date
  project : AirExpense
  deriving Repr, ToJson, FromJson

structure FishTreasury where
  road : RoadLedger
  fishingTax : Nat
  importDuties : Nat
  generalBalance : Nat
  smallEngineBalance : Nat
  oldBoatSafetyBalance : Nat
  allowableAppropriated : Nat
  project : BoatingPurpose
  stopFishing : Bool
  liquidatedCoveredFishDate : Option California.Date
  deriving Repr, ToJson, FromJson

structure HarborBudget where
  project : PortUse
  tax4461Dollars : Nat
  seaway : Nat
  interest : Nat
  appropriation : Nat
  administrativeExpensesToDate : Nat
  deriving Repr, ToJson, FromJson

structure InlandBudget where
  financingTaxDollars : Nat
  projectCostDollars : Nat
  paidUnder102 : Nat
  appropriation : Nat
  construction102 : Bool
  eligibleWaterwayWorks : Bool
  deriving Repr, ToJson, FromJson

def airportOpen (x : FlightTreasury) :=
  !x.stopAirport || x.liquidatedCoveredAirportDate.any (·.stamp < 20281001)
def airportDeposits (x : FlightTreasury) : Nat :=
  if !airportOpen x then 0 else
    x.tax4041c+x.tax4043+x.taxAir+x.tax4081C+x.penalty47107+x.authorizedSupplement+
      (if x.grantFourteenB then 1400000000000 else 0)+(roadBudget x.road).airport
def airportPaid (x : FlightTreasury) : Nat :=
  if x.road.receiptDay.stamp < 20281001 && x.authorizedObligation && x.project != .other then x.expense else 0
def airportFuelPayment (x : FlightTreasury) : Nat :=
  min x.relatedFuelDeposits (x.fuelRefund6420To6427+x.fuelCredit34)

def fishOpen (x : FishTreasury) :=
  !x.stopFishing ||
    x.liquidatedCoveredFishDate.any (·.stamp < transportationCutoff x.road.extension2026)
def fishDeposits (x : FishTreasury) : Nat × Nat :=
  if !fishOpen x then (0,0) else
    let road := roadBudget x.road
    (x.fishingTax+x.importDuties+road.fishing,road.smallEngineWetlands)
def fishAvailable (x : FishTreasury) : Nat :=
  let d := fishDeposits x
  match x.project with
  | .restoration | .highwayEquity => min (x.generalBalance+d.1) x.allowableAppropriated
  | .coastalWetlands => min (x.generalBalance+x.smallEngineBalance+d.1+d.2) x.allowableAppropriated
  | .priorSafety => if x.road.receiptDay.stamp < 20101001 then x.oldBoatSafetyBalance else 0
  | .other => 0
def harborAvailable (x : HarborBudget) : Nat :=
  match x.project with
  | .administration => min x.appropriation (5000000-x.administrativeExpensesToDate)
  | .other => 0
  | _ => x.appropriation
def inlandAvailable (x : InlandBudget) : Nat :=
  if !x.eligibleWaterwayWorks then 0 else
    if x.construction102 then min x.appropriation (x.projectCostDollars/2-x.paidUnder102)
    else x.appropriation

inductive TransportFund where
  | air (depositsCents projectCents generalCents discretionaryCents : Nat) (creditAdjustmentCents : Int)
  | fish (unrestrictedCents wetlandCents projectCents : Nat)
  | water (inflowDollars allowedDollars : Nat)
  deriving Repr, DecidableEq, ToJson

def wetlandEngine : FishTreasury :=
  ⟨{motorboatAcct with motorboat := false, smallEngine := true},0,0,0,0,0,3000,.coastalWetlands,false,none⟩

def airportBudgetValue (x : FlightTreasury) : TransportFund :=
  .air (airportDeposits x) (airportPaid x) (airportFuelPayment x+x.carrierTaxRefund)
    x.diversionGranted (AgencyFunds.trueUp x.estimateFuelCredit x.fuelCredit34)

def fishBudgetValue (x : FishTreasury) : TransportFund :=
  let d := fishDeposits x
  .fish d.1 d.2 (fishAvailable x)

def portBudgetValue (x : HarborBudget) : TransportFund :=
  .water (x.tax4461Dollars+x.seaway+x.interest) (harborAvailable x)

def inlandWorksValue (x : InlandBudget) : TransportFund :=
  .water x.financingTaxDollars (inlandAvailable x)


theorem engine_transfer_restricted :
    fishAvailable wetlandEngine = 1830 ∧
    fishAvailable {wetlandEngine with project := .restoration} = 0 ∧
    inlandAvailable ⟨20000,32000,6900,9500,true,true⟩ = 9100 := by decide +kernel
def airportBudgetRows (x : FlightTreasury) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let a := airportOpen x
  let due (u : AirExpense) := pay (u == x.project) (airportPaid x)

  List.flatten
    [List.replicate 3 [pay a (airportDeposits x)],
     [[pay a x.tax4041c],
      [pay a x.tax4043],
      [pay a x.taxAir],
      [pay a x.tax4081C],
      [pay a x.penalty47107],
      [pay a x.road.lustPortion],
      [pay a x.authorizedSupplement],
      [pay true (airportPaid x)],
      [due .airport],
      [pay (x.project != .airport && x.project != .overhead) (airportPaid x)],
      [due .traffic],
      [due .navigation],
      [due .communications],
      [due .support],
      [pay (x.project != .airport && x.project != .overhead) (airportPaid x)],
      [due .overhead],
      [pay true (airportPaid x)],
      [pay true x.fuelRefund6420To6427],
      [pay true x.fuelCredit34],
      [pay true (airportFuelPayment x)],
      [pay true x.carrierTaxRefund],
      [pay true x.diversionGranted]],
     List.replicate 3 [pay (!a) 0],
     [[ok (x.stopAirport && a)],
      [val (a && x.grantFourteenB) 14000000000]]]

def fishBudgetRows (x : FishTreasury) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let a := fishOpen x
  let d := fishDeposits x
  let due (u : BoatingPurpose) := pay (u == x.project) (fishAvailable x)

  List.flatten
    [[[pay a d.1, pay a d.2],
      [pay a d.1, pay a d.2],
      [pay a x.fishingTax],
      [pay a x.importDuties],
      [pay true (fishAvailable x)],
      [due .restoration],
      [due .highwayEquity],
      [due .coastalWetlands],
      [pay (x.project == .coastalWetlands) (d.2+x.smallEngineBalance)],
      [due .priorSafety]],
     List.replicate 3 [pay (!a) 0],
     [[ok (a && x.stopFishing)],
      [pay a (roadBudget x.road).fishing]]]

def portBudgetRows (x : HarborBudget) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true (x.tax4461Dollars+x.seaway+x.interest)],
   [val true x.tax4461Dollars],
   [val true x.seaway],
   [val true x.interest],
   [val true x.tax4461Dollars],
   [val true (harborAvailable x)],
   [val (x.project == .maintenance) (harborAvailable x)],
   [val (x.project == .toll) (harborAvailable x)],
   [val (x.project == .administration) (harborAvailable x)]]

def inlandWorksRows (x : InlandBudget) : TradeRows :=
  let val (b : Bool) (n : Nat) := valueIf b n

  [[val true x.financingTaxDollars],
   [val true x.financingTaxDollars],
   [val true (inlandAvailable x)],
   [val x.construction102 (x.projectCostDollars/2-x.paidUnder102)]]

inductive TransportBudgetsQuestion where
  | airportBudget (facts : FlightTreasury)
  | fishBudget (facts : FishTreasury)
  | portBudget (facts : HarborBudget)
  | inlandWorks (facts : InlandBudget)
  deriving Repr, ToJson, FromJson

def transportBudgetsPlan : TransportBudgetsQuestion → Plan TradeEffect
  | .airportBudget x => ⟨"US:9502",airportBudgetRows x⟩
  | .fishBudget x => ⟨"US:9504",fishBudgetRows x⟩
  | .portBudget x => ⟨"US:9505",portBudgetRows x⟩
  | .inlandWorks x => ⟨"US:9506",inlandWorksRows x⟩

abbrev transportBudgetsRule := readPlan transportBudgetsPlan
theorem transportBudgets_cases (k : String) (x : TransportBudgetsQuestion) (v : Judgments TradeEffect) :
    resolve (transportBudgetsRule k) x = some v ↔ permits (transportBudgetsRule k) x v :=
  prescribed_effect _ _ _

def transportBudgetsAnswer (x : TransportBudgetsQuestion) :=
  some (match x with
    | .airportBudget q => airportBudgetValue q
    | .fishBudget q => fishBudgetValue q
    | .portBudget q => portBudgetValue q
    | .inlandWorks q => inlandWorksValue q)

def transportBudgetsCalcRule (k : String) (x : TransportBudgetsQuestion) : Option (Resolution TransportFund) := do
  let ok : Bool := match x with
    | .airportBudget _ => k == "US:9502"
    | .fishBudget _ => k == "US:9504"
    | .portBudget _ => k == "US:9505"
    | .inlandWorks _ => k == "US:9506"
  guard ok
  let r ← transportBudgetsAnswer x
  return .onlyWhen true r r

theorem transportBudgetsCalc_exact (k : String) (x : TransportBudgetsQuestion) (r : TransportFund) :
    resolve (transportBudgetsCalcRule k) x = some r ↔ permits (transportBudgetsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
