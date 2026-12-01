import TaxLaw.CheckCorporatePredecessor
import TaxLaw.Imported

namespace TaxLaw.CheckCorporate
open StatutoryCheck Lean
open California (Date)
open SalesAct (Asset PurchaserKind)

structure ServicePurchase where
  asset : Asset
  purchase : Date
  onActiveDuty : Bool
  effectiveDischarge : Option Date
  personalDecisionToUseInStateAtPurchase : Bool
  deriving Repr, ToJson, FromJson

def validServiceDates (x : ServicePurchase) :=
  x.purchase.valid && x.effectiveDischarge.all Date.valid
def serviceException (x : ServicePurchase) :=
  x.asset == .vehicle && x.onActiveDuty &&
    x.effectiveDischarge.all (fun d => x.purchase.stamp < d.stamp)

def BeforeDischarge (x : ServicePurchase) :=
  x.onActiveDuty ∧ x.asset = .vehicle ∧ ∀ d, x.effectiveDischarge = some d → x.purchase.stamp < d.stamp

theorem service_at_purchase (x : ServicePurchase) : serviceException x ↔ BeforeDischarge x := by
  cases h : x.effectiveDischarge <;> simp [serviceException,BeforeDischarge,h] <;> grind

inductive ProtectedMember where
  | bar6248Presumption (mayInferCaliforniaPurposeFromBuyersOwnIntent : Bool)
  deriving Repr, ToJson, DecidableEq

def serviceGap := "Date of purchase and any effective discharge"
def protectMember (x : ServicePurchase) : Outcome ProtectedMember :=
  requireFacts (validServiceDates x) serviceGap
    (assess (serviceException x) true (.bar6248Presumption x.personalDecisionToUseInStateAtPurchase))

def ProtectedBy6249 (x : ServicePurchase) (y : Outcome ProtectedMember) :=
  Supported (validServiceDates x) serviceGap
    (Determination (BeforeDischarge x) True
      (fun v => v = .bar6248Presumption x.personalDecisionToUseInStateAtPurchase) y) y

theorem personal_decision_required (x : ServicePurchase) (y : Outcome ProtectedMember) :
    protectMember x = y ↔ ProtectedBy6249 x y := by
  apply supported Iff.rfl
  exact determines (service_at_purchase x) (by simp) (by intro v; exact eq_comm) y

def orderedHere : ServicePurchase := ⟨.vehicle,⟨2025,4,3⟩,true,none,false⟩
def protectedPurchase := rule ProtectedBy6249 protectMember personal_decision_required orderedHere

theorem before_effective_discharge :
    protectMember orderedHere = .special (.bar6248Presumption false) ∧
    protectMember {orderedHere with effectiveDischarge := some orderedHere.purchase} = .outside := by
  decide +kernel

/-- The ownership fraction, time fraction and commercial-use fraction
    use exact units. Vehicle and vessel distance and aircraft flight
    time are measured in their respective units. -/
structure Share where
  numerator : Nat
  denominator : Nat
  deriving Repr, ToJson, FromJson

def Share.valid (r : Share) := decide (r.numerator ≤ r.denominator)
def Share.atLeastHalf (r : Share) := 0 < r.denominator && 2 * r.numerator ≥ r.denominator
def Share.moreThanHalf (r : Share) := decide (2 * r.numerator > r.denominator)

structure Traveler where
  acquisition : ServicePurchase
  purchaserKind : PurchaserKind
  residentUnderVehicleCode516 : Bool
  interestHeldByResidents516 : Share
  vehicleRegistrableInFirstYear : Bool
  subjectToPropertyTaxInFirstYear : Bool
  inStateTimeDuringFirstYear : Share
  commercialInterstateOrForeignUseDuringSixMonthsAfterEntry : Share
  deriving Repr, ToJson, FromJson

def counts2025 (t : Traveler) :=
  t.residentUnderVehicleCode516 ||
    (t.purchaserKind == .closeCorpOrLLC && t.interestHeldByResidents516.atLeastHalf)

def ResidentBeforeSB1406 (t : Traveler) :=
  t.residentUnderVehicleCode516 ∨
    (t.purchaserKind = .closeCorpOrLLC ∧ 0 < t.interestHeldByResidents516.denominator ∧
      100*t.interestHeldByResidents516.numerator ≥ 50*t.interestHeldByResidents516.denominator)

theorem beneficial_percentage (t : Traveler) : counts2025 t ↔ ResidentBeforeSB1406 t := by
  simp [counts2025,ResidentBeforeSB1406,Share.atLeastHalf]
  grind

def localLink (t : Traveler) :=
  let status := if t.acquisition.asset == .vehicle then t.vehicleRegistrableInFirstYear
       else t.subjectToPropertyTaxInFirstYear
  status || counts2025 t || t.inStateTimeDuringFirstYear.moreThanHalf

def CaliforniaTest (t : Traveler) :=
  ResidentBeforeSB1406 t ∨
  (t.acquisition.asset = .vehicle ∧ t.vehicleRegistrableInFirstYear) ∨
  ((t.acquisition.asset = .vessel ∨ t.acquisition.asset = .aircraft) ∧ t.subjectToPropertyTaxInFirstYear) ∨
  (¬ResidentBeforeSB1406 t ∧
    100*t.inStateTimeDuringFirstYear.numerator > 50*t.inStateTimeDuringFirstYear.denominator)

theorem resident_or_actual_use (t : Traveler) : localLink t ↔ CaliforniaTest t := by
  cases h : t.acquisition.asset <;>
    simp [localLink,CaliforniaTest,←beneficial_percentage,Share.moreThanHalf,h] <;> grind

structure Restoration where
  enteredExclusivelyForRepairRetrofitOrModification : Bool
  vehicleEntryAndUseExclusivelyForWarrantyOrRepair : Bool
  vesselPermit : Bool
  localLicenseRequired : Bool
  localLicenseHeld : Bool
  aircraftFAACertifiedStation : Bool
  aircraftManufacturersMaintenanceFacility : Bool
  vehicleReturnedOutsideOn : Option Date
  vehicleWorkOrderWithPossessionDates : Bool
  vehicleOwnerStatementOfTravelDates : Bool
  deriving Repr, ToJson, FromJson

def facility (x : Restoration) (a : Asset) :=
  x.enteredExclusivelyForRepairRetrofitOrModification && match a with
    | .vehicle => false
    | .vessel => x.vesselPermit && (!x.localLicenseRequired || x.localLicenseHeld)
    | .aircraft => x.aircraftFAACertifiedStation || x.aircraftManufacturersMaintenanceFacility

def Repair (x : Restoration) (a : Asset) :=
  x.enteredExclusivelyForRepairRetrofitOrModification ∧
    ((a = .vessel ∧ x.vesselPermit ∧ (x.localLicenseRequired → x.localLicenseHeld)) ∨
     (a = .aircraft ∧ (x.aircraftFAACertifiedStation ∨ x.aircraftManufacturersMaintenanceFacility)))

theorem facility_credentials (x : Restoration) (a : Asset) : facility x a ↔ Repair x a := by
  cases a <;> simp [facility,Repair]
  grind

def repairs30 (x : Restoration) (a : Asset) (entry : Date) :=
  a == .vehicle && x.vehicleEntryAndUseExclusivelyForWarrantyOrRepair && x.vehicleWorkOrderWithPossessionDates &&
    x.vehicleOwnerStatementOfTravelDates && x.vehicleReturnedOutsideOn.any
      (fun d => Home.ordinal entry ≤ Home.ordinal d && Home.ordinal d < Home.ordinal entry + 30)

def CarWarranty (x : Restoration) (a : Asset) (entry : Date) :=
  a = .vehicle ∧ x.vehicleEntryAndUseExclusivelyForWarrantyOrRepair ∧ x.vehicleWorkOrderWithPossessionDates ∧
    x.vehicleOwnerStatementOfTravelDates ∧ ∃ d, x.vehicleReturnedOutsideOn = some d ∧
      Home.ordinal entry ≤ Home.ordinal d ∧ Home.ordinal d + 1 - Home.ordinal entry ≤ 30

theorem travel_time_included (x : Restoration) (a : Asset) (d : Date) :
    repairs30 x a d ↔ CarWarranty x a d := by
  cases h : x.vehicleReturnedOutsideOn <;> simp [repairs30,CarWarranty,h]
  grind

end TaxLaw.CheckCorporate
