import TaxLaw.MarketEntries
import TaxLaw.ExciseFuel

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure RackTransfer where
  exchangeNotSaleBothRegistered : Bool := false
  inventoryHolder : Bool := false
  beforeOrAtRemoval : Bool := false
  receiverRecorded : Bool := false
  written : Bool := false
  deriving Repr, ToJson, FromJson
def exchangeCovered (x : RackTransfer) := x.exchangeNotSaleBothRegistered &&
  x.inventoryHolder && x.beforeOrAtRemoval && x.receiverRecorded && x.written

structure FuelTrader where
  prescribed : Bool := false
  producesOrImportsBiodieselAlcoholOrSAF : Bool := false
  producesEligible45ZOrSecondGenerationFuel : Bool := false
  bondedOrZoneTerminalOrRefineryOperator : Bool := false
  bondedInventoryPosition : Bool := false
  vesselOperator : Bool := false
  governmentOrEducationCardCredit : Bool := false
  exciseUncollected : Bool := false
  alreadyRegistered : Bool := false
  regularlyTradedCorporation : Bool := false
  newMajorityOwnershipOrAssetsBps : Nat := 0
  reportRequired : Bool := false
  monthlyTransactions : Nat := 0
  claimProvision : String := ""
  securityDemanded : Bool := false
  lienReleaseRequestedOnTransfer : Option California.Date := none
  acceptedBondOrSubstitution : Bool := false
  reason4222c : Bool := false
  willful4041a1Or4081DefaultMills : Nat := 0
  dutyAndWillfulFailure : Bool := false
  willfullyCaused : Bool := false
  transfer : RackTransfer := {}
  deriving Repr, ToJson, FromJson
structure FuelCompliance where
  registrationRequired : Bool
  mustReregister : Bool
  electronicReports : Bool
  returnWithClaim : Bool
  quarterly : Bool
  responseBy : Option California.Date
  transferLienDischarge : Bool
  jointDefaultMills : Nat
  delivererExemptAtRack : Bool
  deriving Repr, DecidableEq, ToJson
def tradeRequirements (x : FuelTrader) : FuelCompliance :=
  let needed := x.prescribed || x.producesOrImportsBiodieselAlcoholOrSAF ||
    x.producesEligible45ZOrSecondGenerationFuel || x.bondedOrZoneTerminalOrRefineryOperator || x.bondedInventoryPosition ||
     (x.governmentOrEducationCardCredit && x.exciseUncollected)
  let changed := (x.alreadyRegistered || needed) && !x.regularlyTradedCorporation &&
    x.newMajorityOwnershipOrAssetsBps > 5000
  let jointDue := if x.dutyAndWillfulFailure || x.willfullyCaused then x.willful4041a1Or4081DefaultMills else 0
  let deadline := x.lienReleaseRequestedOnTransfer.map (California.Statute.plusDays 90)
  ⟨needed, changed, x.reportRequired && x.monthlyTransactions ≥ 25,
   ["34","40","40A"].contains x.claimProvision,["4041(b)(2)","6426","6427(e)"].contains x.claimProvision,
   deadline,deadline.isSome && x.acceptedBondOrSubstitution,jointDue,exchangeCovered x.transfer⟩

def validTrade (x : FuelTrader) : Option FuelCompliance :=
  if x.newMajorityOwnershipOrAssetsBps ≤ 10000 && x.lienReleaseRequestedOnTransfer.all California.Date.valid
  then some (tradeRequirements x) else none

def mandatoryFuelNumberRows (x : FuelTrader) : TradeRows :=
  let r := tradeRequirements x
  let registration (b : Bool) := traceIf (b && r.registrationRequired) "Register"
  let security (s : String) := traceIf x.securityDemanded s

  List.flatten
    [[[registration true],
      [registration x.bondedOrZoneTerminalOrRefineryOperator],
      [registration x.bondedOrZoneTerminalOrRefineryOperator],
      [registration x.bondedInventoryPosition],
      [traceIf (r.registrationRequired && x.vesselOperator) "Display prescribed identification"]],
     List.replicate 3 [registration (x.governmentOrEducationCardCredit && x.exciseUncollected)],
     [[traceIf r.mustReregister "Register again"],
      [security "Bond as condition"],
      [security "Bond as condition"],
      [security "Trade property lien"],
      [security "Trade property lien"],
      [security "Consent for other property"],
      [security "6323 rules"],
      [dateIf r.responseBy.isSome (r.responseBy.getD ⟨2025,1,1⟩), traceIf r.transferLienDischarge "Discharge or release required"],
      [traceIf x.reason4222c "Denial, suspension or revocation"]],
     List.replicate 3 [traceIf x.reportRequired "Information reporting"],
     [[traceIf r.electronicReports "Electronic return"]]]

def officerFuelDutyRows (x : FuelTrader) : TradeRows :=
  let liable (b : Bool) := ratioIf b (tradeRequirements x).jointDefaultMills 1000

  [[liable (x.willful4041a1Or4081DefaultMills>0)],
   [liable x.dutyAndWillfulFailure],
   [liable x.willfullyCaused],
   [liable (x.willful4041a1Or4081DefaultMills>0)]]

def benefitFuelReportRows (x : FuelTrader) : TradeRows :=
  let r := tradeRequirements x
  let claiming := r.returnWithClaim || r.quarterly

  [[traceIf claiming "Include prescribed information"],
   [traceIf r.returnWithClaim "File at claim"],
   [traceIf r.quarterly "Quarterly return"],
   [traceIf claiming "Include prescribed information"],
   [traceIf (claiming && r.registrationRequired && x.reason4222c) "4222(c) rules"]]

def exchangedFuelRows (x : FuelTrader) : TradeRows :=
  let t := x.transfer
  let term (b : Bool) := traceIf b "Exchange condition met"

  [[valueIf (exchangeCovered t) 0],
   [term t.exchangeNotSaleBothRegistered],
   [term t.inventoryHolder],
   [term t.beforeOrAtRemoval],
   [term t.receiverRecorded],
   [term t.written]]

def licensedRack : FuelTrader :=
 {prescribed := true,monthlyTransactions := 25, reportRequired := true, claimProvision := "6426",
  transfer := ⟨true,true,true,true,true⟩, newMajorityOwnershipOrAssetsBps := 5000}
theorem trading_thresholds :
    (tradeRequirements licensedRack).electronicReports &&
    !(tradeRequirements licensedRack).mustReregister &&
    (tradeRequirements {licensedRack with newMajorityOwnershipOrAssetsBps := 5001}).mustReregister &&
    !(tradeRequirements {licensedRack with monthlyTransactions := 24}).electronicReports := by decide +kernel

def fuelLicenseCalcRule (k : String) (x : FuelTrader) : Option (Resolution FuelCompliance) := do
  guard (["US:4101","US:4103","US:4104","US:4105"].contains k)
  let r ← validTrade x
  return .onlyWhen true r r

theorem fuelLicenseCalc_exact (k : String) (x : FuelTrader) (r : FuelCompliance) :
    resolve (fuelLicenseCalcRule k) x = some r ↔ permits (fuelLicenseCalcRule k) x r :=
  prescribed_effect _ _ _

inductive TraderFuelQuestion where
  | mandatoryFuelNumber (facts : FuelTrader)
  | officerFuelDuty (facts : FuelTrader)
  | benefitFuelReport (facts : FuelTrader)
  | exchangedFuel (facts : FuelTrader)
  deriving Repr, ToJson, FromJson

def fuelLicensePlan : TraderFuelQuestion → Plan TradeEffect
  | .mandatoryFuelNumber x => ⟨"US:4101",mandatoryFuelNumberRows x⟩
  | .officerFuelDuty x => ⟨"US:4103",officerFuelDutyRows x⟩
  | .benefitFuelReport x => ⟨"US:4104",benefitFuelReportRows x⟩
  | .exchangedFuel x => ⟨"US:4105",exchangedFuelRows x⟩

abbrev fuelLicenseRule := readPlan fuelLicensePlan
theorem fuelLicense_cases (k : String) (x : TraderFuelQuestion) (v : Judgments TradeEffect) :
    resolve (fuelLicenseRule k) x = some v ↔ permits (fuelLicenseRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
