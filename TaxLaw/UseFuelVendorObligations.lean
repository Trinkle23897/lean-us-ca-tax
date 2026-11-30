import TaxLaw.UsePermit
import TaxLaw.UseFuelRateSchedules
import TaxLaw.ExciseModifiedRates
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
structure DirectFuelAuthority where
  currentPermit : Bool := false
  vendorDesignated : Bool := false
  recurringOutsideOrOffRoad : Bool := false
  repeatedOverpayments : Bool := false
  adequateSecurity : Bool := false
  boardWrittenAuthorityInForce : Bool := false
  deriving Repr, ToJson, FromJson
structure FuelCollection where
  transaction : RoadFuelAssessment
  inStateSale : Bool
  sellerPutsOrCausesPlacementInPropulsionTank : Bool
  privatePassengerVehicle : Bool
  attachedCurrentEmblem : Bool
  unattendedDevice : Bool := false
  specificDeviceAllBulkCertifiedInWriting : Bool := false
  authority : DirectFuelAuthority := {}
  deriving Repr, ToJson, FromJson
def vendorAuthority (q : FuelCollection) : FuelSale.Permission :=
  let a := q.authority
  ⟨a.currentPermit,a.vendorDesignated,a.recurringOutsideOrOffRoad,
   q.transaction.transit.any (fun t => transitExempt false {t with day := q.transaction.day}),
   a.repeatedOverpayments,a.adequateSecurity⟩
def fuelTankSale (q : FuelCollection) :=
  q.sellerPutsOrCausesPlacementInPropulsionTank || (q.unattendedDevice && !q.specificDeviceAllBulkCertifiedInWriting)
def flatExcludesVendor (q : FuelCollection) :=
  q.privatePassengerVehicle && q.attachedCurrentEmblem && annualCoversUse q.transaction
def fuelTankVendor (q : FuelCollection) :=
  ordinaryUseFuel q.transaction.identity && q.inStateSale && fuelTankSale q && !flatExcludesVendor q
def authorizationUsable (q : FuelCollection) :=
  q.authority.vendorDesignated && q.authority.boardWrittenAuthorityInForce
def vendorCollects (q : FuelCollection) :=
  let relieved := authorizationUsable q || writtenAlternativeProtection q.transaction ||
    (annualCoversUse q.transaction && q.attachedCurrentEmblem)
  FuelSale.chargeAndReceiptAtSale ⟨fuelTankVendor q,q.sellerPutsOrCausesPlacementInPropulsionTank,
    q.unattendedDevice,q.specificDeviceAllBulkCertifiedInWriting,relieved⟩
def useVendorRows (src : String) (q : FuelCollection) : Plan RegionalEffect :=
  let vendor := fuelTankVendor q
  let collect := vendorCollects q
  let perSale := measuredAlternative q.transaction
  let permission := vendorAuthority q
  ⟨src,if src == "8610" then [regionalRow vendor "Vendor placing or causing fuel placement in the propulsion receptacle.",
     regionalRow (flatExcludesVendor q) "Exclude this delivery to a private passenger vehicle with paid flat tax and current emblem."]
   else [
     regionalRow collect "Collect the tax at sale and give the user the prescribed receipt. Exempt use may require a later refund." ++
       [clause (collect && perSale.isSome) False (regionalMoney (perSale.getD 0)),
        clause (collect && perSale.isNone) False (.review "Check the statutory units, product and use rate."),
        clause (vendor && !collect && writtenAlternativeProtection q.transaction) False
          (.instruction "Written prepayment representation leaves responsibility with the owner or operator.")],
     regionalRow (q.inStateSale && q.unattendedDevice) (if q.specificDeviceAllBulkCertifiedInWriting then
       "The written all-bulk certificate for this mechanism rebuts tank delivery. Forego collection." else
       "Presume tank delivery for this unattended device."),
     regionalRow (vendor && authorizationUsable q) "Written authorization covering purchases from this vendor relieves collection.",
     regionalRow (FuelSale.mayAuthorize permission) "Board may issue written authorization." ++
       regionalRow (q.authority.boardWrittenAuthorityInForce && !FuelSale.conditionsMet permission)
         "Board may revoke the authorization because a condition no longer holds."]⟩
def vendorCase : FuelCollection :=
  ⟨ordinaryRoadCase,true,false,false,false,true,false,{}⟩
theorem device_certificate_and_authorization :
    vendorCollects vendorCase ∧ !vendorCollects {vendorCase with specificDeviceAllBulkCertifiedInWriting := true} ∧
    !vendorCollects {vendorCase with transaction := alternateGasCase} ∧
    vendorCollects {vendorCase with authority := {boardWrittenAuthorityInForce := true}} ∧
    !vendorCollects {vendorCase with authority := {boardWrittenAuthorityInForce := true, vendorDesignated := true}} := by decide +kernel

structure PublicFuelAccommodation where
  providingCALawGovernment : Bool
  receivingDifferentCALawGovernment : Bool
  validProviderUserPermit : Bool
  validReceiverUserPermit : Bool
  boardFoundProviderAgreesToReportAndPay : Bool
  boardFoundBothAgreeToRecordsAndReports : Bool
  deriving Repr, ToJson, FromJson
def eligiblePublicProvider (q : PublicFuelAccommodation) :=
  q.providingCALawGovernment && q.receivingDifferentCALawGovernment && q.validProviderUserPermit && q.validReceiverUserPermit &&
    q.boardFoundProviderAgreesToReportAndPay && q.boardFoundBothAgreeToRecordsAndReports
def publicFuelRows (src : String) (q : PublicFuelAccommodation) : Plan Effect :=
  ⟨src,[directRow (eligiblePublicProvider q) "Board may authorize this accommodation in writing without requiring a vendor permit.",
    directRow (q.providingCALawGovernment && q.receivingDifferentCALawGovernment)
      "Political subdivisions include all governmental organizations formed and operating under state law."]⟩
theorem borrowing_requires_permit (q : PublicFuelAccommodation) (h : !q.validReceiverUserPermit) :
    eligiblePublicProvider q = false := by simp_all [eligiblePublicProvider]

structure UseBusinessTransfer where
  permitHolder : Bool
  activelyVendTaxableFuel : Bool
  transferredBusiness : Bool
  notifiedBoard : Bool
  surrenderedPermit : Bool
  transfereeUsedPermit : Bool
  actualOrConstructiveKnowledge : Bool
  transfereeUnpaidTaxCents : Nat
  periodEnd : Date
  paid : Date
  rates : Observations
  transfereePenaltiesSectionAndCents : List (Nat × Nat)
  boardRelievedPenalties : Bool
  deriving Repr, ToJson, FromJson
def fuelTransferDebt (x : UseBusinessTransfer) :=
  x.permitHolder && x.transferredBusiness && FuelSale.transferLiable (!x.notifiedBoard && !x.surrenderedPermit)
    x.transfereeUsedPermit x.actualOrConstructiveKnowledge
def transferredFuelFines (x : UseBusinessTransfer) :=
  ((x.transfereePenaltiesSectionAndCents.filter fun p =>
    FuelSale.finesFollow (fuelTransferDebt x) x.boardRelievedPenalties p.1).map (·.2)).sum
def permitTransferRows (src : String) (q : UseBusinessTransfer) : Plan Effect :=
  let liable := fuelTransferDebt q
  let inactive := q.permitHolder && !q.activelyVendTaxableFuel
  let interest := if q.periodEnd.valid then
    monthlyAfterDue q.transfereeUnpaidTaxCents q.rates (Procedure.monthEndAfter q.periodEnd 1) q.paid else none
  ⟨src,[directRow inactive "Surrender the vendor permit immediately for cancellation. Board may revoke for inactivity.",
    directRow liable "Transferor owes the tax and section 8777 interest, respectively." ++
      [clause liable False (.cents q.transfereeUnpaidTaxCents),clause (liable && interest.isSome) False (.cents (interest.getD 0)),
       clause (liable && interest.isNone) False (.review "Check the period, payment and applicable monthly rates.")],
    directRow liable "Only sanctions under sections 8779, 8876 and 9352 pass to the transferor, subject to discretionary relief." ++
      [clause liable False (.cents (transferredFuelFines q))]]⟩
def vendorTransferCase : UseBusinessTransfer :=
  ⟨true,false,true,false,false,true,true,10000,⟨2025,6,30⟩,⟨2025,8,15⟩,ordinaryObservations,
    [(8779,1000),(8780,2500),(8876,100),(9352,300),(9353,900)],false⟩
theorem transfer_fine_whitelist :
    transferredFuelFines vendorTransferCase = 1400 ∧
    transferredFuelFines {vendorTransferCase with boardRelievedPenalties := true} = 0 ∧
    !fuelTransferDebt {vendorTransferCase with notifiedBoard := true} ∧
    !fuelTransferDebt {vendorTransferCase with surrenderedPermit := true} := by decide +kernel
end TaxLaw.StateProcedureLaw
