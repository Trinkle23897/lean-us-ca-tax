import TaxLaw.ReviewProcedureCommon
import TaxLaw.TransportSalesLevies

namespace TaxLaw.ReviewProcedure
open Lean BusinessCreditsLaw
open California (Date)

structure RetailInstallments where
  vehicle : VehicleFirstSale
  scheduledPriceDollars : List Nat
  deriving Repr, ToJson, FromJson

-- §4052(d) directs the Secretary to prescribe similar rules.
-- The rule for retail sales and taxable leases is §145.4052-1(a)(5).
def firstSaleCharge (x : RetailInstallments) : Option Nat := do
  let v := x.vehicle
  guard (v.day.valid && x.scheduledPriceDollars.sum == v.saleOrAcquisitionPrice)
  return grossVehicleCents v - v.priorTireTaxCents

def installmentTerms (x : RetailInstallments) : Findings :=
  match firstSaleCharge x with
  | none => [showIf true (.missing "Reconcile installments with the sales or acquisition price.")]
  | some charge =>
    [showIf true (.finding "Taxable first disposition" (eligibleSale4051 x.vehicle)),
     showIf (eligibleSale4051 x.vehicle) (.date x.vehicle.day),
     showIf true (.cents charge),
     showIf (charge > 0) (.duty "The entire retail tax accrues at the taxable sale or lease. Later installments do not defer this liability."),
     showIf true (.reference "Treas. Reg. §145.4052-1(a)(5). See §4216(c)–(d) separately for manufacturers' excise taxes.")]

def deferredTruck : RetailInstallments := ⟨heavyVehicle,[10000,40000,40000]⟩
def installmentRule := ReviewEvidence.rule installmentTerms deferredTruck

theorem price_schedule_independent (sale : VehicleFirstSale) (a b : List Nat) (same : a.sum = b.sum) :
    firstSaleCharge ⟨sale,a⟩ = firstSaleCharge ⟨sale,b⟩ := by simp [firstSaleCharge,same]

theorem truck_deferment_boundary :
    firstSaleCharge deferredTruck = some 1123200 ∧
    firstSaleCharge ⟨heavyVehicle,[10000]⟩ = none ∧
    firstSaleCharge ⟨{heavyVehicle with transaction := .resale},[90000]⟩ = some 0 := by decide +kernel

structure EconomyRecord where
  vehicle : NewPassengerCars
  modelType : String
  modelYear : Nat
  annualProductionPeriod : Option (Date × Date)
  rulePromulgated : Date
  amendment : Option Date
  amendmentMerelyTechnicalOrClerical : Bool
  -- EPA gas-guzzler determination for the model type, distinct from
  -- the fuel-economy value printed for consumers on a mileage label.
  determination : Option (String × Nat × Nat)
  deriving Repr, ToJson, FromJson

def productionStart (x : EconomyRecord) : Option Date := do
  let jan : Date := ⟨x.modelYear,1,1⟩
  guard jan.valid
  let some (a,b) := x.annualProductionPeriod | return jan
  guard (a.valid && b.valid && a.stamp ≤ jan.stamp && jan.stamp ≤ b.stamp)
  return a

def economyProcedure (x : EconomyRecord) : Option Bool := do
  let start ← productionStart x
  guard (x.rulePromulgated.valid &&
    x.amendment.all (fun d => d.valid && x.rulePromulgated.stamp ≤ d.stamp))
  let early := fun (d : Date) => decide ((Procedure.months d 12).stamp ≤ start.stamp)
  return early x.rulePromulgated && (x.amendmentMerelyTechnicalOrClerical || x.amendment.all early)

def modelDetermination (x : EconomyRecord) : Option Nat := do
  let (model,year,tenths) ← x.determination
  guard (model != "" && model == x.modelType && year == x.modelYear && tenths > 0)
  return tenths

def modelTax (x : EconomyRecord) : Option Nat := do
  guard (x.modelYear ≥ 1991)
  let v := x.vehicle
  if !(taxedAutomobile v && (v.manufacturedOrImported || v.lengthened)) then return 0
  guard (economyProcedure x == some true)
  let rate ← modelDetermination x
  return 100 * passengerTax {v with epaModelMPGTenths := rate}

def economyEvidence (x : EconomyRecord) : Findings :=
  let finding := modelDetermination x
  [showIf true (.reference "The EPA Administrator determines model type and gas-guzzler fuel economy under the statutory 55% urban and 45% highway procedures or comparable procedures."),
   showIf true (.finding "Passenger automobile under §4064(b)(1)" (taxedAutomobile x.vehicle)),
   showIf (economyProcedure x).isSome (.finding "Procedure and substantive amendments satisfy the twelve-month lead time" (economyProcedure x == some true)),
   showIf finding.isSome (.finding "Supplied mileage matches the EPA model-year determination" (finding == some x.vehicle.epaModelMPGTenths)),
   showIf true (match modelTax x with
     | some n => .cents n
     | none => .missing "Match an EPA gas-guzzler determination and timely promulgated procedures to the model and production year.")]

def epaRecord : EconomyRecord :=
  ⟨lastTaxedCar,"A",2025,some (⟨2024,9,1⟩,⟨2025,8,31⟩),⟨2023,9,1⟩,none,false,some ("A",2025,224)⟩
def economyRule := ReviewEvidence.rule economyEvidence epaRecord
theorem mileage_type_and_lead_time :
    modelTax epaRecord = some 100000 ∧
    modelTax {epaRecord with determination := some ("A",2025,225)} = some 0 ∧
    modelTax {epaRecord with determination := some ("A",2024,224)} = none ∧
    modelTax {epaRecord with amendment := some ⟨2023,9,2⟩} = none ∧
    modelTax {epaRecord with amendment := some ⟨2023,9,2⟩, amendmentMerelyTechnicalOrClerical := true} =
      some 100000 := by decide +kernel
end TaxLaw.ReviewProcedure
