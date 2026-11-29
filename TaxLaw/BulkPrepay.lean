import TaxLaw.SpecialNotices
import TaxLaw.Diesel
import California.Excise
namespace TaxLaw.Merchants
open Lean SourceReading Procedure
inductive Product where
 | motorExAviation | diesel | jet
 deriving ToJson, FromJson, Repr, DecidableEq
def published (product : Product) (day : Date) :=
  let late := day.month > 6
  match product with
  | .motorExAviation => if late then 750 else 800
  | .diesel => if late then 3850 else 4450
  | .jet => if late then 1250 else 1500
structure Dealer where
  kind : Product
  supplyingUnderPart2or31 : Bool
  serviceStationCapacity : Bool
  jetDealerCapacity : Bool
  jetBulk60052a1b1OrC : Bool
  taxableEventActualDeemedOrButForDyedOrTrainExemption : Bool
  motorSaleOrOutsideTerminalTransferForValueOrTerminalChangeOfPositionholder : Bool
def wholesale (x : Dealer) := !x.supplyingUnderPart2or31 &&
  !(if x.kind == .jet then x.jetDealerCapacity else x.serviceStationCapacity)
def activeSupplier (x : Dealer) := x.supplyingUnderPart2or31 &&
  x.taxableEventActualDeemedOrButForDyedOrTrainExemption &&
  !(x.kind == .jet && x.jetBulk60052a1b1OrC)
def fuelSeller : Article "CA:6480" :=
  ⟨onFacts (fun q : Dealer => (wholesale q,activeSupplier q))⟩

structure FarmCertificate where
  priorQualifiedSalesCents : Nat
  priorTaxableSalesCents : Nat
  primarilyBulkAtLeast500GallonsOrUnattended : Bool
  properlyStatesReasonablyExpected6357_1Volume : Bool
  coveredMilliGallons : Nat
  deriving ToJson, FromJson, Repr
def eligible (x : FarmCertificate) :=
  x.priorQualifiedSalesCents*4 > x.priorTaxableSalesCents &&
  x.primarilyBulkAtLeast500GallonsOrUnattended && x.properlyStatesReasonablyExpected6357_1Volume
def farmFree (x : Option FarmCertificate) := ((x.filter eligible).map (·.coveredMilliGallons)).getD 0
def avoidDouble : Article "CA:6480.9" :=
  ⟨direct eligible (fun x => (x.coveredMilliGallons,
      "Seller need not collect on covered diesel. Issuer owes retained taxes and nonqualifying sales tax for sale period."))⟩
structure FuelSale where
  onDay : Date
  person : Dealer
  milliGallons : Nat
  buyerWholesalerNoMotorStorageResellsByStateContract : Bool
  certificateFurnishedAndRetainedNeverPossessedPrescribedDeliveryStateTanks : Bool
  farm : Option FarmCertificate
def fuelUnits (q : FuelSale) := match q.person.kind with
  | .motorExAviation => if q.buyerWholesalerNoMotorStorageResellsByStateContract &&
      q.certificateFurnishedAndRetainedNeverPossessedPrescribedDeliveryStateTanks then 0 else q.milliGallons
  | .diesel => q.milliGallons - farmFree q.farm
  | .jet => q.milliGallons
def sold (q : FuelSale) := q.person.motorSaleOrOutsideTerminalTransferForValueOrTerminalChangeOfPositionholder
def mustPay (q : FuelSale) := q.onDay.valid2025 && (activeSupplier q.person || wholesale q.person && sold q)
def prepaid (q : FuelSale) := California.Excise.perUnit
  (if sold q then fuelUnits q else q.milliGallons) (published q.person.kind q.onDay)
def fuelDue : Article "CA:6480.1" :=
  ⟨direct mustPay (fun q => (prepaid q,if sold q then "collect" else "supplier must prepay"))⟩
def supplierReport : Article "CA:6480.2" :=
  ⟨direct (fun p : Dealer × Bool × Bool => p.1.supplyingUnderPart2or31 || wholesale p.1)
    (fun p => (p.2.1,true,p.2.2,"May require buyer list if necessary and supplemental reports. Failure under 7153."))⟩
def fuelForm : Article "CA:6480.3" :=
  ⟨direct (fun p : Dealer × Date × Nat => p.1.supplyingUnderPart2or31 || wholesale p.1)
    (fun p => (monthEndAfter p.2.1 1,p.2.2))⟩
structure Unpaid where
  supplierOrWholesalerDueLate : Nat
  knowingOrIntentional : Bool
  adjustedBP : List Nat
def fuelPunishment : Article "CA:6480.4" :=
  ⟨onFacts (fun q : Unpaid =>
    (nearest q.supplierOrWholesalerDueLate (if q.knowingOrIntentional then 25 else 10),
     Insurers.simpleCents q.supplierOrWholesalerDueLate false q.adjustedBP))⟩
def supplierSecurity : Article "CA:6480.7" :=
  ⟨onFacts (fun monthlyLiabilityCents : Nat =>
    (min (3*monthlyLiabilityCents) 50000000,"Discretionary in addition to §7486 bonds. Return auction surplus."))⟩
theorem certificate_boundary (x : FarmCertificate) (h : 4*x.priorQualifiedSalesCents = x.priorTaxableSalesCents) :
    farmFree (some x) = 0 := by
  have : eligible x = false := by unfold eligible; grind
  simp [farmFree,Option.filter,this]
end TaxLaw.Merchants
