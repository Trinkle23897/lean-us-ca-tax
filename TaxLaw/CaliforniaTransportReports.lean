import TaxLaw.ExciseFilingAuthority
import TaxLaw.FuelReturns

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive TransportRole where
  | terminal | pipeline | vessel | train | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive TransportItem where
  | holderNamesAndNumbers | receipts | rackHolderVolumeAndDates | fuelStored | destinationStates
  | quantityDelivered | deliveryPlaces | deliveryDates | supplierAndGallons | additionalFields
  deriving DecidableEq, Repr, ToJson, FromJson
structure PeriodicFiling where
  coveredPeriodEnds : Date
  agencyDueForRequiredAlternativePeriod : Option Date
  filed : Option Date
  prescribedAndAuthenticated : Bool
  deriving Repr, ToJson, FromJson
def transportDeadline (x : PeriodicFiling) : Option Date := do
  let day := ExciseAssessment.ordinaryReport x.coveredPeriodEnds x.agencyDueForRequiredAlternativePeriod
  guard (x.coveredPeriodEnds.valid && day.valid && x.coveredPeriodEnds.stamp ≤ day.stamp)
  return day
def deliveredInTime (x : PeriodicFiling) :=
  (transportDeadline x).any fun last => x.filed.any fun d => d.valid && d.stamp ≤ last.stamp
def filingDuty (active quarterly : Bool) (f : PeriodicFiling) : List (Norm Effect) :=
  let due := transportDeadline f
  [clause active False (.instruction (if quarterly then
    "File an authenticated quarterly report or return in the prescribed form. The board may prescribe another period."
    else "File an authenticated monthly report or return in the prescribed form. The board may prescribe another period.")),
   clause (active && due.isSome) False (.deadline (due.getD f.coveredPeriodEnds)),
   clause (active && due.isNone) False (.review "Verify reporting period and any alternative due date."),
   clause (active && f.filed.isSome && (!deliveredInTime f || !f.prescribedAndAuthenticated)) False
      (.review "Check timing, prescribed form and authentication of this filing.")]
structure TransportReport where
  role : TransportRole
  dieselPart : Bool
  filing : PeriodicFiling
  reportedAcrossAllLocations : List TransportItem
  destinationWasProvided : Bool
  otherFieldsRequested : Bool
  reportingExemptPurchases : Bool
  filedInaccurateOrImproperReport : Bool
  writtenApproval : Bool
  consentAndAuthorizationGiven : Bool
  irsReturnFiledAndCovered : Bool
  approvalWithdrawn : Bool
  deriving Repr, ToJson, FromJson
def quarterlyTrainReport (src : String) := src == "60107" || src == "7403.2"
def terminalReport (src : String) := src == "60204" || src == "7652.5"
def pipelineReport (src : String) := src == "60204.5" || src == "7652.7"
def reportingOperator (src : String) (x : TransportReport) :=
  x.dieselPart == (src == "60204" || src == "60204.5" || src == "60204.6" || src == "60107") &&
    if terminalReport src then x.role == .terminal
    else if pipelineReport src then x.role == .pipeline || x.role == .vessel
    else x.role == .train
def substituteReport (src : String) (x : TransportReport) :=
  ExciseAssessment.substitute (reportingOperator src x && (terminalReport src || pipelineReport src))
    x.writtenApproval x.consentAndAuthorizationGiven x.irsReturnFiledAndCovered x.approvalWithdrawn
def reportRequired (src : String) (x : TransportReport) :=
  reportingOperator src x && !substituteReport src x
def operatorReportRows (src : String) (x : TransportReport) : Plan Effect :=
  let covered := reportingOperator src x
  let required := reportRequired src x
  let quarterly := quarterlyTrainReport src
  let describe := fun (condition : Bool) (r : TransportItem) (s : String) =>
    directRow (required && condition) s ++
    [clause (required && condition && x.filing.filed.isSome) (x.reportedAcrossAllLocations.contains r)
      (.review "Required report item missing or incomplete.")]
  let fuel := if x.dieselPart then "diesel fuel" else "motor vehicle fuel"
  let first := directRow required ("Report " ++ fuel ++ " activity to the board in its prescribed form.")
  let additional := describe x.otherFieldsRequested .additionalFields "Include other information required by the board."
  let due := filingDuty required quarterly x.filing
  let federal := directRow covered "Board may approve in writing or rescind substitution by consent to IRS release under IRC 6103 of the 26 CFR 48.4101-2 return." ++
    directRow (substituteReport src x) "The approved federal-return authorization satisfies this report."
  let terminal := [first,
    describe true .holderNamesAndNumbers "Give each position holder's name and license number for each terminal.",
    describe true .receipts "Report receipts at each terminal.",
    describe true .rackHolderVolumeAndDates "Report position holder, volume and dates for rack removals at each terminal.",
    describe true .fuelStored "Report amounts stored at each terminal.",
    describe x.destinationWasProvided .destinationStates "Report rack removal destination states to the extent provided.",
    additional,due,federal]
  let cargo := [first,
    describe true .quantityDelivered (if pipelineReport src then "Report fuel delivered to each terminal or refinery."
      else if x.dieselPart then "Report diesel deliveries into, out of and within this state."
      else "Report motor fuel, alcohol and aircraft jet fuel delivered into, out of and within this state."),
    describe true .deliveryPlaces "Report each delivery location.",
    describe true .deliveryDates "Report dates of delivery."] ++
    if src == "7652.7" then [additional,due,federal]
    else if src == "60204.5" then [additional ++ due,federal] else [additional ++ due]
  let applySupplier := directRow covered "Apply supplier administrative provisions to this train operator."
  let revoke := directRow (covered && x.filedInaccurateOrImproperReport)
    (if x.dieselPart then "May revoke the section 60106.1 permit." else "May revoke the section 7403.1 license.")
  let exempt := [
    directRow (covered && x.reportingExemptPurchases) "Reporting is required for the exempt purchase privilege.",
    describe true .supplierAndGallons (if x.dieselPart then "Report supplier name, permit number and exempt undyed diesel gallons."
      else "Report supplier name, license number and exempt motor vehicle fuel gallons."),
    additional,due] ++ (if src == "60107" then [revoke,applySupplier] else [applySupplier,revoke])
  ⟨src,if terminalReport src then terminal else if quarterly then exempt else cargo⟩
def filingExample : PeriodicFiling := ⟨⟨2025,3,31⟩,none,some ⟨2025,4,29⟩,true⟩
def transportReportExample (src : String) : TransportReport :=
  ⟨if terminalReport src then .terminal else if pipelineReport src then .pipeline else .train,
    src == "60204" || src == "60204.5" || src == "60204.6" || src == "60107",
    filingExample,[.holderNamesAndNumbers,.receipts,.rackHolderVolumeAndDates,.fuelStored,.destinationStates,
      .quantityDelivered,.deliveryPlaces,.deliveryDates,.supplierAndGallons],
    true,false,quarterlyTrainReport src,false,false,false,false,false⟩
theorem monthly_federal_substitution_limit :
    let t := {transportReportExample "60204" with
      writtenApproval := true, consentAndAuthorizationGiven := true, irsReturnFiledAndCovered := true}
    !reportRequired "60204" t ∧ reportRequired "60204" {t with approvalWithdrawn := true} ∧
    reportRequired "60204.6" {t with role := .train} ∧ !reportingOperator "7652.5" t ∧
    transportDeadline filingExample = some ⟨2025,4,30⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
