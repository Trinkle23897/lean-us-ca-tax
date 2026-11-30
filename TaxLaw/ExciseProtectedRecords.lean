import TaxLaw.FuelInformationExchange

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

inductive RecordSource where
  | collectingOffice | otherPartOfficer | health | toxicControl | spillAdministrator
  | oilPublicDuty | beneficiaryAgency | stateWaterBoard | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive RecordContent where
  | examinedBusinessInformation | financialReport | financialReturn | reportOrCopy
  | returnOrCopy | reportParticularsBook | returnParticularsBook | billing
  | taxpayerInformationInRequiredSubmission | otherTaxpayerInformation
  | wineExportBuyersOrIndividualSales | wineExportTotalReceipts | other
  deriving DecidableEq, Repr, ToJson, FromJson
inductive DisclosureBasis where
  | examination (order : ExecutiveInspection)
  | debt (recipient : LiabilityRecipient) (directInterest limitedToUnpaidOrRequiredCharges : Bool)
  | government (terms : MotorFuelExchange)
  | lien (ownerOrInterestInMotorVehicle subjectToLien taxDueFromUserOnly : Bool)
  | interstateShipment (productOfThisPart otherStateOfficials : Bool)
  | beneficiary (receivingAgency : RecordSource)
      (relatesToAgencyFee onBehalf interagencyAgreement fundingProgram : Bool)
  | lead (toFeepayer aboutHistoricallyAssociatedFeepayer necessaryForLeadFee informationPracticesActAllows : Bool)
  | petroleum (stateOrFederalAgency coveredLawEnforcement coveredInformationInPossession necessary : Bool)
  | vesselAgent (ownerOrOperatorSubjectTo71215 limitedToUnpaidOrRequiredCharges : Bool)
  | publish (statutoryEnvironmentalDataOnly : Bool)
  | tankFee (fromLesseeOperatorOrPetroleumProvider toFeepayer necessaryForFee : Bool)
  | none
  deriving Repr, ToJson, FromJson
structure ExciseFileTransfer where
  source : RecordSource
  content : RecordContent
  basis : DisclosureBasis
  dutyWithinPart : Bool := false
  obtainedUnderPart : Bool := true
  containsFeepayerDataFromRequiredReturnOrReport : Bool := false
  investigatedUser : Bool := true
  developSpecifiedInStateData : Bool := false
  disclosedOrAllowedExamination : Bool := false
  deriving Repr, ToJson, FromJson
def protectedActor (src : String) (q : ExciseFileTransfer) :=
  q.source == .collectingOffice ||
    if src == "46751" then q.source == .spillAdministrator || q.source == .oilPublicDuty
    else q.dutyWithinPart || q.source == .otherPartOfficer ||
      (src == "43651" && (q.source == .health || q.source == .toxicControl)) ||
      (src == "55381" && q.source == .beneficiaryAgency)
def protectedFile (src : String) (q : ExciseFileTransfer) : Bool :=
  let k : RecordContent := q.content
  match src with
  | "43651" => k != .other || q.containsFeepayerDataFromRequiredReturnOrReport
  | "46751" | "55381" => q.containsFeepayerDataFromRequiredReturnOrReport ||
      k == .taxpayerInformationInRequiredSubmission || k == .reportOrCopy ||
      (src == "46751" && k == .reportParticularsBook)
  | "9255" => (q.investigatedUser && k == .examinedBusinessInformation) ||
      k == .financialReturn || k == .returnOrCopy || k == .returnParticularsBook
  | "30455" => k == .examinedBusinessInformation || k == .financialReport ||
      k == .reportOrCopy || k == .reportParticularsBook
  | "32455" => k == .wineExportBuyersOrIndividualSales
  | _ => false
def environmentOffice : String → RecordSource
  | "46751" => .spillAdministrator | "43651" => .toxicControl | "50159" => .stateWaterBoard | _ => .other
def requiredTransfer (src : String) (q : ExciseFileTransfer) :=
  q.source == .collectingOffice && q.obtainedUnderPart &&
    match q.basis with
    | .beneficiary office related forAgency agreement funding =>
      match src with
      | "43651" => related && forAgency && (office == .health || office == .toxicControl)
      | "46751" | "50159" => office == environmentOffice src
      | "55381" => office == .beneficiaryAgency && related && (forAgency || agreement || funding)
      | _ => false
    | _ => false
def environmentalUse (src : String) (q : ExciseFileTransfer) :=
  environmentOffice src != .other && q.obtainedUnderPart && q.developSpecifiedInStateData &&
    (q.source == .collectingOffice || q.source == environmentOffice src)
def exceptedTransfer (src : String) (q : ExciseFileTransfer) : Bool :=
  let office := q.source == .collectingOffice
  let debtFile := src != "32455" && src != "50159"
  match q.basis with
  | .examination o => debtFile && governorAccess false o
  | .debt r i narrow => debtFile && unpaidDataMayPass (src == "55381") r i narrow
  | .government f => src == "9255" && office && fuelInformationAllowed "9255.1" f
  | .lien owner lien amount => src == "9255" && owner && lien && amount
  | .interstateShipment matchProduct state => (src == "32455" || src == "30455") && office && matchProduct && state
  | .beneficiary .. => requiredTransfer src q
  | .lead a b c d => src == "43651" && a && b && c && d
  | .petroleum a b c d => src == "46751" && office && a && b && c && d
  | .vesselAgent covered limited => src == "55381" && covered && limited
  | .tankFee fromSource toOwner needed => src == "50159" && office && fromSource && toOwner && needed
  | .publish onlyData =>
    (src == "32455" && office && q.content == .wineExportTotalReceipts) ||
    (environmentOffice src != .other && q.source == environmentOffice src && onlyData)
  | .none => false
def barredTransfer (src : String) (q : ExciseFileTransfer) :=
  protectedActor src q && protectedFile src q && !exceptedTransfer src q
def executiveViolation (q : ExciseFileTransfer) :=
  match q.basis with | .examination o => orderBreached o | _ => false
def improperTransfer (src : String) (q : ExciseFileTransfer) :=
  (q.disclosedOrAllowedExamination && barredTransfer src q) || (src == "9255" && executiveViolation q)
def environmentalLabels : String → String
  | "50159" => "petroleum underground storage tanks"
  | "43651" => "generation and disposal of hazardous or extremely hazardous waste"
  | _ => "oil spill prevention, abatement and cleanup"
def exciseSecrecyRows (src : String) (q : ExciseFileTransfer) : Plan Effect :=
  let may := exceptedTransfer src q
  let required := directRow (requiredTransfer src q) "The collecting office must furnish all information in scope to the specified agency."
  let published := match q.basis with | .publish .. => may | _ => false
  let environment := directRow (environmentalUse src q) ("May develop in-state data on " ++ environmentalLabels src ++ ".") ++
    directRow published (if src == "46751" then "Administrator may publish oil and renewable fuel spill prevention, abatement and cleanup data."
      else "Responsible environmental agency may make these data public.")
  let order := match q.basis with
    | .examination o => if src == "32455" then [] else executiveRows false (src != "30455") o
    | _ => []
  let bar := directRow (barredTransfer src q) "Disclosure or examination of the protected information is unlawful." ++ order
  let debt := directRow (match q.basis with | .debt .. => may | _ => false)
    "May disclose liability items and unpaid or collectible amounts within the interested representative exception."
  let shipments := directRow (match q.basis with | .interstateShipment .. => may | _ => false)
    "Board may exchange these interstate shipment records with officials of another state."
  let penalty := directRow (improperTransfer src q)
    "Misdemeanor. Court may impose a fine up to $1,000 or imprisonment up to one year, or both."
  let outside := directRow true "Access to data collected under other state or local laws follows those laws."
  let specificLabel : Option String := match q.basis with
    | .government .. => some "Furnish within section 9255.1 and observe its purpose restrictions."
    | .lien .. => some "May furnish tax due to a motor vehicle owner or interest holder under the lien."
    | .lead .. => some "May disclose the necessary childhood lead poisoning fee evidence within the Information Practices Act."
    | .petroleum .. => some "May furnish necessary crude oil, petroleum products and renewable fuel enforcement information."
    | .vesselAgent .. => some "May disclose these fee determination and collection amounts to the vessel agent."
    | .tankFee .. => some "May disclose to the feepayer only as necessary for assessment, administration and verification."
    | _ => none
  let specific := directRow (may && specificLabel.isSome) (specificLabel.getD "")
  ⟨src,match src with
    | "30455" => [bar,debt,shipments,penalty]
    | "32455" => [bar ++ directRow published "Board may publish total wine export receipts.",shipments]
    | "9255" => [bar ++ debt ++ specific,penalty]
    | "43651" => [required,environment,bar,debt,outside,specific]
    | "46751" => [required,environment,bar,specific,debt,outside]
    | "55381" => [required,bar,debt,specific]
    | _ => [required,environment,specific]⟩
def protectedTransferExample (src : String) : ExciseFileTransfer :=
  { source := .collectingOffice, content := .reportOrCopy,
    basis := match src with
      | "9255" => .government fuelRegistrationRequest
      | "46751" | "43651" | "50159" => .beneficiary (environmentOffice src) true true false false
      | "30455" | "32455" => .interstateShipment true true
      | _ => .debt .predecessor true true }
theorem fee_disclosure_boundaries :
    let q := protectedTransferExample "55381"
    exceptedTransfer "55381" q ∧ barredTransfer "43651" q ∧
    !requiredTransfer "43651" {q with basis := .beneficiary .health false true true true} ∧
    requiredTransfer "55381" {q with basis := .beneficiary .beneficiaryAgency true false false true} ∧
    barredTransfer "32455" {q with basis := .publish true, content := .wineExportBuyersOrIndividualSales} ∧
    !exceptedTransfer "46751" {q with basis := .publish true} ∧
    exceptedTransfer "46751" {q with basis := .publish true, source := .spillAdministrator} ∧
    !exceptedTransfer "43651" {q with basis := .lead true true true false} := by decide +kernel
end TaxLaw.StateProcedureLaw
