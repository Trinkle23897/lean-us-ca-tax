import TaxLaw.Resale
import TaxLaw.Home
namespace TaxLaw.SalesAct
open California SourceReading Lean

inductive PurchaserKind where
  | individual | closeCorpOrLLC | partnershipLPOrLLP | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure Residence where
  kind : PurchaserKind
  residentGiven516 : Bool
  residentInterestBps : Nat
  anyResidentBeneficialOwner : Bool
  shellPurposeFound : Bool
  deriving ToJson, FromJson, Repr

-- A finding of purpose requires independent evidence. The
-- nonexhaustive indicators in §6248(a)(1)(C) are no substitutes
-- for that finding. Use CDTFA's old text for 2025.
def deemedResident (sb1406 : Bool) (x : Residence) :=
  x.residentGiven516 ||
  ((x.kind == .closeCorpOrLLC || (sb1406 && x.kind == .partnershipLPOrLLP)) &&
    (x.residentInterestBps ≥ 5000 || (sb1406 && x.shellPurposeFound &&
        (x.residentInterestBps > 0 || x.anyResidentBeneficialOwner))))

theorem old_shell_rule (x : Residence) (below : x.residentInterestBps < 5000)
    (other : x.residentGiven516 = false) : deemedResident false x = false := by
  simp [deemedResident,Nat.not_le.mpr below,other]

def import1941 : Article "CA:6246" := ⟨direct (fun broughtByPurchaser : Bool => broughtByPurchaser)
  (fun _ => "Presume retail purchase on or after 1935-07-01 for use, storage or consumption in CA.")⟩

structure Delivery where
  sb1406Applies : Bool
  deliveredOutside : Bool
  purchaser : Residence
  retailerKnew : Bool
  signedRetainedDesignatedOutsideUses : Bool
  otherProofSatisfactory : Bool

def presumeDelivery (s : Delivery) :=
   s.deliveredOutside && s.retailerKnew &&
     (if s.sb1406Applies then deemedResident true s.purchaser else s.purchaser.residentGiven516)

def externalDelivery : Article "CA:6247" := ⟨direct presumeDelivery
  (fun s => ("Presumed acquired for and consumed in CA.",
    s.signedRetainedDesignatedOutsideUses || s.otherProofSatisfactory))⟩

inductive Asset where
  | vehicle | vessel | aircraft
  deriving DecidableEq, Repr, ToJson, FromJson

structure Import where
  asset : Asset
  buyer : Residence
  boughtOutside : Date
  broughtIn : Date
  statutoryVersionAndBindingContractResolved : Bool
  caVehicleRegistrationOrPersonalPropertyTaxInFirstYear : Bool
  caUseOrStorageOverHalfFirstYear : Bool
  qualifyingInterstateOrForeignCommerce : Bool
  activeDutyBoughtBeforeDischarge : Bool
  independentCAIntentAtPurchase : Bool
  solelyQualifiedVesselOrAircraftRepair : Bool
  onlyVehicleWarrantyOrRepairTravelIncluded : Bool
  vehicleWentBackOutside : Option Date
  datedWorkOrderAndTravelStatement : Bool
  documentedOutsideUseIntent : Bool
  departmentAcceptedRebuttal : Option Bool
  deriving ToJson, FromJson, Repr

def armedExclusion (p : Import) := p.asset == .vehicle && p.activeDutyBoughtBeforeDischarge

def warrantyDays (p : Import) :=
  p.vehicleWentBackOutside.map (fun d => Home.ordinal d+1-Home.ordinal p.broughtIn)

def warranty (p : Import) :=
  p.asset == .vehicle && p.onlyVehicleWarrantyOrRepairTravelIncluded && p.datedWorkOrderAndTravelStatement &&
    (warrantyDays p).any (fun n => 0 < n && n ≤ 30)

inductive Presumption where
  | inquire | excludedCommerce | noPresumption | militaryOwnIntent | militaryWithoutOwnIntent
  | repairExcluded | presumed | awaitingRebuttal | rebutted
  deriving Repr, ToJson, DecidableEq

def evidenceStatus (p : Import) :=
  if !(warranty p || p.documentedOutsideUseIntent) then Presumption.presumed
  else match p.departmentAcceptedRebuttal with
    | none => .awaitingRebuttal | some true => .rebutted | some false => .presumed

def imported (p : Import) (sb1406 : Bool) : Presumption :=
  if !p.statutoryVersionAndBindingContractResolved then .inquire
  else if armedExclusion p then
    if p.independentCAIntentAtPurchase then .militaryOwnIntent else .militaryWithoutOwnIntent
  else if p.qualifyingInterstateOrForeignCommerce then .excludedCommerce
  else if p.asset != .vehicle && p.solelyQualifiedVesselOrAircraftRepair then .repairExcluded
  else if Procedure.withinMonths p.boughtOutside 12 p.broughtIn &&
    (deemedResident sb1406 p.buyer || p.caVehicleRegistrationOrPersonalPropertyTaxInFirstYear ||
    p.caUseOrStorageOverHalfFirstYear) then evidenceStatus p else .noPresumption

def importedProperty : Article "CA:6248" := ⟨direct (fun _ : Import × Bool => true)
  (fun x => imported x.1 x.2)⟩
def militaryVehicle : Article "CA:6249" := ⟨direct armedExclusion
  (fun p => ("No §6248 presumption.", p.independentCAIntentAtPurchase))⟩

theorem preserve_inquiry (p : Import) (newer : Bool)
    (unresolved : p.statutoryVersionAndBindingContractResolved = false) : imported p newer = .inquire := by
  simp [imported, unresolved]

structure Assessment where
  daysInCAForRepairs : Option Nat
  repairDocumentationMeets30Days : Bool
  consideredResident2025 : Bool
  status : Presumption
  deriving Repr, ToJson, DecidableEq

def arrival (p : Import) : Except String Assessment := do
  if !p.boughtOutside.valid2025 || !p.broughtIn.valid2025 ||
     p.broughtIn.stamp < p.boughtOutside.stamp ||
     p.vehicleWentBackOutside.any (fun d => !d.valid || d.stamp < p.broughtIn.stamp) ||
     p.buyer.residentInterestBps > 10000 ||
     (p.departmentAcceptedRebuttal == some true && !(warranty p || p.documentedOutsideUseIntent)) then
    throw "Review import dates, ownership or basis for rebuttal"
  return ⟨warrantyDays p,warranty p,deemedResident false p.buyer,imported p false⟩

def repairTrip (days : Nat) (finding : Option Bool) : Import :=
  ⟨.vehicle,⟨.individual,true,0,false,false⟩,⟨2025,3,1⟩,⟨2025,5,1⟩,true,false,false,
     false,false,false,false,true,some ⟨2025,5,days⟩,true,false,finding⟩

theorem evidentiary_status :
    imported (repairTrip 30 none) false = .awaitingRebuttal ∧
    imported (repairTrip 30 (some true)) false = .rebutted ∧
    imported (repairTrip 31 none) false = .presumed := by decide +kernel

end TaxLaw.SalesAct
