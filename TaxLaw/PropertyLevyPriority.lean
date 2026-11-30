import TaxLaw.ExciseLienRemedies

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure VehicleCollection where
  taxableUseInCalifornia : Option Date
  qualifiedMotorVehicle : Bool
  isVehicleInWhichFuelWasUsed : Bool
  isPersonalPropertyOfUser : Bool
  interstateUser : Bool
  paidOrSoldToPay : Bool
  amounts : ExciseSecurity.Amounts
  privateLienOrEncumbrance : Bool
  privateTitleInterest : Bool
  engineUsesTaxableFuel : Bool
  isPassengerVehicle465 : Bool
  allAmountsOnCertificateDayCents : Nat
  paidCents : Nat
  furnishedSecurityApprovedForPayment : Bool
  clearanceIssuedByBoard : Bool
  deriving Repr,ToJson,FromJson
def ownershipTransfer (x : VehicleCollection) :=
  !x.engineUsesTaxableFuel || x.isPassengerVehicle465 || x.clearanceIssuedByBoard
def licenseCleared (x : VehicleCollection) :=
  x.paidCents ≥ x.allAmountsOnCertificateDayCents || x.furnishedSecurityApprovedForPayment
def motorProperty (diesel : Bool) (x : VehicleCollection) : ExciseSecurity.FuelVehicle :=
  let personal := x.isPersonalPropertyOfUser && (!diesel || x.interstateUser)
  ⟨x.taxableUseInCalifornia,x.qualifiedMotorVehicle,x.isVehicleInWhichFuelWasUsed || personal,
   x.paidOrSoldToPay,x.amounts⟩
def motorLienRows (src : String) (x : VehicleCollection) : Plan Effect :=
  let diesel := ["60441","60442","60443","60444"].contains src
  let fuel := motorProperty diesel x
  let v := ExciseSecurity.vehicle diesel fuel
  let correct := fuel.taxableUseInCalifornia.any Date.valid
  let valid := correct && v.attachedOn.isSome
  let live := valid && ExciseSecurity.held diesel fuel
  let ordinary := if diesel then "§60445" else "§8996"
  let priority := live && (x.privateLienOrEncumbrance || (x.isVehicleInWhichFuelWasUsed && x.privateTitleInterest))
  let rows := if src == "8995" then [
      [clause (x.engineUsesTaxableFuel && !ownershipTransfer x) False
         (Effect.instruction "DMV cannot transfer registered ownership before board excise tax clearance."),
       clause (x.engineUsesTaxableFuel && licenseCleared x) False (.instruction "Board may issue a clearance certificate.")],
      directRow x.isPassengerVehicle465 "Vehicle Code §465 passenger vehicle exempt from transfer clearance."]
    else if src == "60441" || src == "8991" then [[
      clause live False (Effect.instruction ("Execution lien on the specified vehicle and user's covered personal property notwithstanding " ++ ordinary ++ ".")),
      clause live False (.cents v.currentSecured)]]
    else if src == "60442" || src == "8992" then [[
      clause valid False (Effect.instruction "Lien attaches at the time of taxable operation in California."),
      clause valid False (.deadline (v.attachedOn.getD ⟨0,0,0⟩))]]
    else if src == "60443" || src == "8993" then
      [directRow live "Keep the lien until payment of tax, interest and penalties or sale in payment."]
    else [[clause priority False (Effect.instruction
       "Tax and interest take priority over private liens, encumbrances and the conditional vendor's or other legal title rights in the vehicle."),
       clause priority False (.cents v.againstPrivate)]]
  ⟨src,rows⟩
def motorCase : VehicleCollection :=
  ⟨some ⟨2025,9,12⟩,true,true,false,false,false,⟨100000,5000,10000⟩,true,false,true,false,151,150,false,false⟩
theorem transfer_clearance :
    let personal := {motorCase with isVehicleInWhichFuelWasUsed := false, isPersonalPropertyOfUser := true}
    (motorProperty true personal).vehicleOrCoveredPersonalProperty = false ∧
    (motorProperty false personal).vehicleOrCoveredPersonalProperty ∧
    licenseCleared motorCase = false ∧
    ownershipTransfer {motorCase with paidCents := 151} = false ∧
    ownershipTransfer {motorCase with isPassengerVehicle465 := true} := by decide +kernel

structure RailProperty where
  leviedOrToBeLeviedYear : Nat
  assessedPrivateCar : Bool
  otherPersonalProperty : Bool
  realProperty : Bool
  belongsToAssessee : Bool
  amounts : ExciseSecurity.Amounts
  paidInFull : Bool
  soldInSatisfaction : Bool
  privateLienOrEncumbrance : Bool
  conditionalVendorOrTitleHolder : Bool
  deriving Repr,ToJson,FromJson
def privateCarProperty (p : RailProperty) :=
  p.belongsToAssessee && (p.assessedPrivateCar || p.otherPersonalProperty)
def railroadLienPriority (p : RailProperty) :=
  privateCarProperty p && !p.paidInFull && !p.soldInSatisfaction &&
    (p.privateLienOrEncumbrance || (p.assessedPrivateCar && p.conditionalVendorOrTitleHolder))
def railroadPropertyRows (src : String) (p : RailProperty) : Plan Effect :=
  let live := privateCarProperty p && !p.paidInFull && !p.soldInSatisfaction
  let attachment : Date := ⟨p.leviedOrToBeLeviedYear,1,1⟩
  let priority := src == "11494" && railroadLienPriority p
  ⟨src,[[
    clause (src == "11491" && live) False (.instruction "Lien on private cars and other personal property with the effect of a levied execution."),
    clause (src == "11491" && p.realProperty && p.belongsToAssessee) False (.instruction "Apply §11495 to real property."),
    clause (src == "11492" && privateCarProperty p && attachment.valid) False (.instruction "Personal property lien attaches at 12:01 a.m."),
    clause (src == "11492" && privateCarProperty p && attachment.valid) False (.deadline attachment),
    clause (src == "11493" && live) False (.instruction "Removal barred pending full payment or sale in payment."),
    clause priority False (.instruction "Paramount over the specified private lien, encumbrance or title interest."),
    clause ((src == "11491" && live) || priority) False (.cents (ExciseSecurity.full p.amounts))]]⟩

inductive FiduciaryService where
  | personal | mail (ccp1013 recordAddress : Bool)
  deriving Repr,ToJson,FromJson
structure GrantorLien where
  trustIncomeTaxableToGrantorPart10 : Bool
  grantorUnpaidCents : Nat
  ftbFiling7171 : Option Date
  servicesOnFiduciaries : List (FiduciaryService × Date)
  trustOwnsOrAcquiredRealOrPersonalProperty : Bool
  inRecordingCounty : Bool
  acquisitionDay : Date
  firstDayExpired : Option Date
  deriving Repr,ToJson,FromJson
def validTrustMethod : FiduciaryService → Bool
  | .personal => true
  | .mail ccp recordAddress => ccp && recordAddress
def firstTrustNotice (q : GrantorLien) : Option Date := do
  let filed ← q.ftbFiling7171
  guard filed.valid
  let valid := q.servicesOnFiduciaries.filter (fun (s,d) => validTrustMethod s && d.valid && filed.stamp ≤ d.stamp)
  valid.foldl (fun first (_,d) => some (Procedure.earlier d first)) none
def attachesToTrust (q : GrantorLien) : Option Date := do
  let notice ← firstTrustNotice q
  guard (q.trustIncomeTaxableToGrantorPart10 && q.grantorUnpaidCents > 0 &&
    q.trustOwnsOrAcquiredRealOrPersonalProperty && q.inRecordingCounty && q.acquisitionDay.valid)
  let day := Procedure.later q.acquisitionDay (some notice)
  guard (q.firstDayExpired.all (fun d => d.valid && day.stamp < d.stamp))
  return day
def grantorLienRows (src : String) (q : GrantorLien) : Plan Effect :=
  let day := attachesToTrust q
  let reaches := src == "19223" && day.isSome
  let service := firstTrustNotice q
  ⟨src,[[
    clause reaches False (.instruction "Grantor tax lien on trust property has the force, effect and priority of a §19221 lien."),
    clause reaches False (.cents q.grantorUnpaidCents),clause reaches False (.deadline (day.getD q.acquisitionDay)),
    clause (src == "19224" && q.ftbFiling7171.isSome) False
       (.instruction "Serve any one fiduciary personally or by CCP §1013 mail to the FTB record address."),
    clause (src == "19224" && service.isSome) False (.deadline (service.getD q.acquisitionDay))]]⟩
def jointTrust : GrantorLien :=
  ⟨true,6200,some ⟨2025,5,1⟩,[(.mail true false,⟨2025,5,10⟩),(.personal,⟨2025,5,17⟩)],
    true,true,⟨2025,6,9⟩,some ⟨2026,2,1⟩⟩
theorem one_fiduciary_and_later_acquisition :
    firstTrustNotice jointTrust = some ⟨2025,5,17⟩ ∧ attachesToTrust jointTrust = some ⟨2025,6,9⟩ ∧
    attachesToTrust {jointTrust with inRecordingCounty := false} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
