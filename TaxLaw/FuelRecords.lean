import TaxLaw.UsePermit
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
inductive Access where
 | enforcementOfficialRequest (essential confinedToPurpose : Bool)
 | stateFederalAgency (necessaryInvestigateOrEnforce : Bool)
 | interstateUserInformation (stateFederalRegistrationOrLicensing : Bool)
 | lienHolder (qualifyingVehicle property dueOnly : Bool)
 | governor (validOrderIncludingRequiredReciprocity withinDisclosureLimit : Bool)
 | successorFiduciaryAssigneeGuarantor (directInterest onlyAllowedItems : Bool)
 | other
def exchange (allowsInterstateRegistration : Bool) : Access → Bool
 | .enforcementOfficialRequest a b => a && b
 | .stateFederalAgency a => a
 | .interstateUserInformation a => allowsInterstateRegistration && a
 | _ => false
def noDisclosureException (diesel : Bool) (x : Access) :=
 !(match x with
 | .lienHolder vehicle property due => due && (vehicle || diesel && property)
 | .governor a b | .successorFiduciaryAssigneeGuarantor a b => a && b
 -- Both §9255.1(c) and §60608(c) allow interstate registration enforcement.
 | v => exchange true v)
structure RackRecord where
 removalDay : Date
 shippingPaper : Bool
 volumeAndDate : Bool
 receiver : Bool
 holderOrCustomer : Bool
 requiredFederalData : Bool
 dyeStatus : Bool
def completeRecord (diesel : Bool) (x : RackRecord) :=
 x.shippingPaper && x.volumeAndDate && x.receiver && x.holderOrCustomer &&
 x.requiredFederalData && (!diesel || x.dyeStatus)
def retention (diesel : Bool) (x : RackRecord) :=
 let atTerminalUntil := months x.removalDay 3
 (completeRecord diesel x,atTerminalUntil,months atTerminalUntil 48)
theorem diesel_extra (x : RackRecord) :
 completeRecord true x = true ↔ completeRecord false x = true ∧ x.dyeStatus = true := by simp [completeRecord]
def notifyEquipment (day : Date) (equipOrTransfer : Bool) (p : Power) :=
 if day.valid && day.stamp≥19760101 && equipOrTransfer && [Power.lpg,.cng,.lng].contains p
 then some (California.Statute.plusDays 10 day) else none
def management_8251 : Article "CA:8251" :=
  ⟨onFacts (fun reservedToController : Bool => (!reservedToController,true))⟩
def management_60601 : Article "CA:60601" :=
  ⟨CivicProperty.institution "Enforce, adopt and enforce rules and define limits on retroactivity."⟩
def personnel_8252 : Article "CA:8252" :=
  ⟨direct (fun necessary : Bool => necessary) (fun _ => "Agency may employ authorized staff for efficient administration.")⟩
def personnel_60602 : Article "CA:60602" :=
  ⟨personnel_8252.rule⟩
def personnel_9252 : Article "CA:9252" :=
  ⟨personnel_8252.rule⟩
def books_8253 : Article "CA:8253" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (officialOrAuthorizedAgent,coveredPerson,forCompliance) := q
    officialOrAuthorizedAgent && coveredPerson && forCompliance)⟩
def books_60606 : Article "CA:60606" :=
  ⟨books_8253.rule⟩
def books_9254 : Article "CA:9254" :=
  ⟨books_8253.rule⟩
def conference_8254 : Article "CA:8254" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (neededOtherStateCollaboration,_outsideCA) := q
    neededOtherStateCollaboration)⟩
def conference_60607 : Article "CA:60607" :=
  ⟨conference_8254.rule⟩
def share_8255 : Article "CA:8255" :=
  ⟨onFacts (exchange false)⟩
def share_9255_1 : Article "CA:9255.1" :=
  ⟨onFacts (exchange true)⟩
def share_60608 : Article "CA:60608" :=
  ⟨onFacts (exchange true)⟩
example :
    let access := Access.interstateUserInformation true
    exchange true access ∧ !exchange false access ∧
    !noDisclosureException false access ∧ !noDisclosureException true access ∧
    noDisclosureException false (.lienHolder false true true) := by decide +kernel
def receipts_8301 : Article "CA:8301" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (listedPerson,failureToKeep) := q
    (listedPerson,listedPerson && failureToKeep, 8402))⟩
def receipts_60604 : Article "CA:60604" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (listedPerson,failureToKeep) := q
    (listedPerson,listedPerson && failureToKeep, 60706))⟩
def receipts_9253 : Article "CA:9253" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (listedPerson,failureToKeep) := q
    (listedPerson,listedPerson && failureToKeep))⟩
def record_8302 : Article "CA:8302" :=
  ⟨direct (fun x : RackRecord => x.removalDay.valid) (retention false)⟩
def record_60605 : Article "CA:60605" :=
  ⟨direct (fun x : RackRecord => x.removalDay.valid) (retention true)⟩
def inspection_8303 : Article "CA:8303" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (requiredRecord,boardOrRepresentative) := q
    requiredRecord && boardOrRepresentative)⟩
def underOath_8304 : Article "CA:8304" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (agencyDemand,licensedListedClass) := q
    agencyDemand && licensedListedClass)⟩
def confidential_9255 : Article "CA:9255" :=
  ⟨onFacts (fun q : Access × Bool =>
    let (x,prohibitedDisclosure) := q
    if prohibitedDisclosure && noDisclosureException false x then some (1000,12) else none)⟩
def dmvInquiry_9256 : Article "CA:9256" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (beforeRegistration,taxablePropulsion) := q
    (beforeRegistration,beforeRegistration && taxablePropulsion))⟩
def conversion_9258 : Article "CA:9258" :=
  ⟨onFacts (fun q : Date × Bool × Power =>
    let (day,equipsOrTransfers,fuel) := q
    notifyEquipment day equipsOrTransfers fuel)⟩
def confidential_60609 : Article "CA:60609" :=
  ⟨onFacts (fun q : Bool × Access =>
    let (protectedAccessByOfficial,x) := q
    protectedAccessByOfficial && noDisclosureException true x)⟩
def inspection_60603 : Article "CA:60603" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Nat =>
    let (credentials,writtenNotice,reasonableHours,authorizedSite,authorizedScope,reasonableSamplesAndDetention,refusals) := q
    let valid := credentials && writtenNotice && reasonableHours && authorizedSite && authorizedScope && reasonableSamplesAndDetention
    (valid,if valid then 1000*refusals else 0))⟩
end TaxLaw.FuelSale
