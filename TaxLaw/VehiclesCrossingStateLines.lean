import TaxLaw.DeliveryDatesAndResidence
namespace TaxLaw.RetailTransactionsLaw
open Lean
open SalesAct

/-- Transactions spanning amendments or older binding contracts
    require separate resolution. Use exact representable ownership
    shares. A shell-company purpose must be found independently. -/
def validEntry (b : Bool) (q : SalesAct.Import) :=
    amendedDate b q.boughtOutside && amendedDate b q.broughtIn &&
    q.boughtOutside.stamp≤q.broughtIn.stamp && q.statutoryVersionAndBindingContractResolved &&
    q.vehicleWentBackOutside.all (fun t => t.valid && t.stamp≥q.broughtIn.stamp) &&
    q.buyer.residentInterestBps≤10000 &&
    (q.departmentAcceptedRebuttal != some true || warranty q || q.documentedOutsideUseIntent)

def firstYearUse (after : Bool) (p : SalesAct.Import) :=
    Procedure.withinMonths p.boughtOutside 12 p.broughtIn &&
       (deemedResident after p.buyer || p.caVehicleRegistrationOrPersonalPropertyTaxInFirstYear ||
         p.caUseOrStorageOverHalfFirstYear)

def militaryResult (q : SalesAct.Import) :=
    if q.independentCAIntentAtPurchase then Presumption.militaryOwnIntent else .militaryWithoutOwnIntent

def specialEntry (q : SalesAct.Import) : Option Presumption :=
    if armedExclusion q then some (militaryResult q)
    else if q.qualifyingInterstateOrForeignCommerce then some .excludedCommerce
    else if q.asset != .vehicle && q.solelyQualifiedVesselOrAircraftRepair then some .repairExcluded
    else none

def arrivalRule (amended : Bool) (q : SalesAct.Import) :=
    if validEntry amended q then some (imported q amended) else none

theorem qualifying_imports (amended : Bool) (q : SalesAct.Import) (v : Presumption) :
    arrivalRule amended q=some v ↔ validEntry amended q ∧
      (specialEntry q=some v ∨
       (specialEntry q=none ∧
         (if firstYearUse amended q then v=evidenceStatus q else v = .noPresumption))) := by
    have vld : validEntry amended q → q.statutoryVersionAndBindingContractResolved := by
       simp [validEntry];grind
    cases a : validEntry amended q
    · simp [arrivalRule,a]
    · have resolved := vld a
      simp [arrivalRule,a,imported,resolved,firstYearUse,specialEntry,militaryResult];grind

def servicePurchase (q : SalesAct.Import) : Option Presumption :=
    if armedExclusion q then some (militaryResult q) else none

theorem independent_intent_required (x : SalesAct.Import) (v : Option Presumption) :
    some (servicePurchase x)=some v ↔
       ((x.asset = .vehicle ∧ x.activeDutyBoughtBeforeDischarge ∧
        v=some (if x.independentCAIntentAtPurchase then .militaryOwnIntent else .militaryWithoutOwnIntent)) ∨
        ((x.asset≠.vehicle ∨ ¬x.activeDutyBoughtBeforeDischarge) ∧ v=none)) := by
    simp [servicePurchase,armedExclusion,militaryResult];grind

theorem travel_and_facility_time (x : SalesAct.Import) (d : California.Date) (e : x.vehicleWentBackOutside=some d)
    (chronological : Home.ordinal d ≥ Home.ordinal x.broughtIn) :
    warranty x ↔ x.asset = .vehicle ∧ x.onlyVehicleWarrantyOrRepairTravelIncluded ∧
       x.datedWorkOrderAndTravelStatement ∧ Home.ordinal d < Home.ordinal x.broughtIn+30 := by
    simp [warranty,warrantyDays,e];grind

theorem indicators_do_not_establish_purpose (s : Residence)
    (low : s.residentInterestBps<5000) (n : s.residentGiven516=false)
    (unproven : s.shellPurposeFound=false) : deemedResident true s=false := by
    simp [deemedResident,n,unproven];grind

def outsideCar (b : Bool) : SalesAct.Import :=
    let day := if b then 2026 else 2025
    {repairTrip 30 none with
      boughtOutside:=⟨day,10,1⟩
      broughtIn:=⟨day,11,19⟩
      buyer:=buyerPartnership
      onlyVehicleWarrantyOrRepairTravelIncluded:=false
      vehicleWentBackOutside:=none}

def transferOrder (intended : Bool) : SalesAct.Import :=
   {outsideCar false with activeDutyBoughtBeforeDischarge:=true,independentCAIntentAtPurchase:=intended}
end TaxLaw.RetailTransactionsLaw
