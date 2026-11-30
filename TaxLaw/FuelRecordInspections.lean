import TaxLaw.CaliforniaTransportReports
import TaxLaw.FuelRecords
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RemovalFile where
  terminalOperatorRackRemoval : Bool
  diesel : Bool
  day : Date
  shippingDocument : Bool
  dyeStatusNoted : Bool
  quantitiesAndDates : Bool
  positionHolderOrCustomer : Bool
  physicalRecipient : Bool
  relevantFederalFields : Bool
  inspectionDay : Date
  availableAtThatTerminal : Bool
  availableAtControlledLocation : Bool
  deriving Repr, ToJson, FromJson
def removalRecord (q : RemovalFile) : FuelSale.RackRecord :=
  ⟨q.day,q.shippingDocument,q.quantitiesAndDates,q.physicalRecipient,
   q.positionHolderOrCustomer,q.relevantFederalFields,q.dyeStatusNoted⟩
def activeRetention (q : RemovalFile) :=
  let dates := FuelSale.retention q.diesel (removalRecord q)
  q.day.valid && q.inspectionDay.valid && q.day.stamp ≤ q.inspectionDay.stamp &&
    q.inspectionDay.stamp ≤ dates.2.2.stamp
def locatedRecord (q : RemovalFile) :=
  let dates := FuelSale.retention q.diesel (removalRecord q)
  if q.inspectionDay.stamp ≤ dates.2.1.stamp then q.availableAtThatTerminal
  else q.availableAtControlledLocation
def removalRows (src : String) (diesel : Bool) (q : RemovalFile) : Plan Effect :=
  let active := q.terminalOperatorRackRemoval && q.diesel == diesel
  let (complete,terminal,retained) := FuelSale.retention diesel (removalRecord q)
  let require := fun (present : Bool) (name : String) => directRow active name ++
    [clause (active && activeRetention q) present (.review "Required record item missing.")]
  let beginning := [
    directRow active "For each terminal maintain a record for each removal through the rack." ++
      directRow (active && complete) "All required record fields are present.",
    require q.shippingDocument "Keep the bill of lading or other shipping document."]
  let amount := require q.quantitiesAndDates "Volume and date of removal."
  let holder := require q.positionHolderOrCustomer "Identity of position holder or customer."
  let carrier := require q.physicalRecipient "Identity of the person who physically received the fuel."
  let middle := if diesel then [
    require q.dyeStatusNoted "Whether dyed as required by EPA or IRS.",amount,holder,carrier]
    else [amount,carrier,holder]
  ⟨src,beginning ++ middle ++ [
    require q.relevantFederalFields "Other records required by 26 CFR 48.4101-1.",
    [clause (active && q.day.valid) False (.instruction "Keep at the removal terminal for at least three months and under operator control for at least four more years."),
     clause (active && q.day.valid) False (.deadline terminal),
     clause (active && q.day.valid) False (.deadline retained),
     clause (active && activeRetention q) (locatedRecord q) (.review "Required record unavailable at the prescribed location."),
     clause (active && (!q.inspectionDay.valid || !q.day.valid)) False (.review "Verify removal and examination dates.")]]⟩
def removalExample (diesel : Bool) : RemovalFile :=
  ⟨true,diesel,⟨2025,1,31⟩,true,true,true,true,true,true,⟨2025,5,1⟩,false,true⟩
theorem rack_holding_period :
    let q := removalExample true
    activeRetention q ∧ locatedRecord q ∧
    !locatedRecord {q with inspectionDay := ⟨2025,4,30⟩} ∧
    activeRetention {q with inspectionDay := ⟨2029,4,30⟩} ∧
    !activeRetention {q with inspectionDay := ⟨2029,5,1⟩} ∧
    !FuelSale.completeRecord true (removalRecord {q with dyeStatusNoted := false}) := by decide +kernel

inductive DieselInspectionAction where
  | productionStorageOrTransportContainer | connectedEquipment | taxBooks
  | detain (vehicleTrainVessel toInspectTanks onInspectionPremises reasonableNecessaryDuration : Bool)
  | sample (reasonableQuantityNeededForComposition : Bool)
  | other
  deriving Repr, ToJson, FromJson
structure DieselInspection where
  stateOfficerOrEmployee : Bool
  credentialsAndWrittenNoticeToResponsiblePerson : Bool
  reasonableMannerAndTimeAccountingForBusinessHours : Bool
  placeMayProduceOrStoreTaxableDiesel : Bool
  siteWithPotentialEvidenceOfEvasion : Bool
  stateOrIRSDesignatedSite : Bool
  identifiedAsDieselInspectionSite : Bool
  action : DieselInspectionAction
  refusalsOfThisInspection : Nat
  deriving Repr, ToJson, FromJson
def siteForInspection (q : DieselInspection) :=
  (q.placeMayProduceOrStoreTaxableDiesel || q.siteWithPotentialEvidenceOfEvasion) &&
    (!q.stateOrIRSDesignatedSite || q.identifiedAsDieselInspectionSite)
def allowableInspectionAction (q : DieselInspection) : Bool :=
  match q.action with
  | .detain covered tanks premises duration => covered && tanks && (premises || q.stateOrIRSDesignatedSite) && duration
  | .sample reasonable => reasonable
  | .other => false
  | _ => true
def inspectionAuthorized (q : DieselInspection) :=
  q.stateOfficerOrEmployee && q.credentialsAndWrittenNoticeToResponsiblePerson &&
    q.reasonableMannerAndTimeAccountingForBusinessHours && siteForInspection q && allowableInspectionAction q
def refusalAmount (q : DieselInspection) :=
  if inspectionAuthorized q then 100000*q.refusalsOfThisInspection else 0
def dieselInspectionRows (src : String) (q : DieselInspection) : Plan Effect :=
  let ok := inspectionAuthorized q
  let detain := match q.action with | .detain .. => true | _ => false
  let sample := match q.action with | .sample .. => true | _ => false
  ⟨src,[
    directRow ok "State officer or employee may enter and conduct this diesel inspection on proper credentials and written notice.",
    directRow q.reasonableMannerAndTimeAccountingForBusinessHours "Manner and time are reasonable with normal business hours taken into account.",
    directRow (siteForInspection q) "The location falls within the inspection authority.",
    directRow q.stateOrIRSDesignatedSite "Identify the designated location as a diesel fuel inspection site.",
    directRow (ok && !detain && !sample) "Inspect fuel, dye or marker containers, connected equipment and liability records.",
    directRow (ok && detain) "May detain to inspect tanks for the reasonably necessary time to determine amount and composition.",
    directRow (ok && sample) "May take and remove a reasonable quantity to test composition.",
    [clause (refusalAmount q > 0) False (.instruction "May fine $1,000 per refusal in addition to other tax or penalties."),
     clause (refusalAmount q > 0) False (.cents (refusalAmount q))]]⟩
def dieselInspectionExample : DieselInspection :=
  ⟨true,true,true,false,true,true,true,.detain true true false true,2⟩
theorem lawful_refusal_conditions :
    refusalAmount dieselInspectionExample = 200000 ∧
    refusalAmount {dieselInspectionExample with identifiedAsDieselInspectionSite := false} = 0 ∧
    refusalAmount {dieselInspectionExample with action := .sample false} = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
