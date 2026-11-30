import TaxLaw.CaliforniaReturnScope
import TaxLaw.PublicTaxData
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure RetailerReport where
  listYear : Nat
  yearBegan : Date
  originalReturnReceived : Option Date
  doingBusinessInState : Bool
  reportedRetailOrManufacturingPrincipalActivity : Bool
  worldwideGrossReceiptsCents : Nat
  deriving Repr, ToJson, FromJson
def reportSupplyChain (q : RetailerReport) :=
  q.listYear ≥ 2012 && q.yearBegan.valid && q.yearBegan.year ≥ 2011 &&
    q.originalReturnReceived.any (fun d => d.valid && q.yearBegan.stamp ≤ d.stamp && d.year < q.listYear) &&
    q.doingBusinessInState && q.reportedRetailOrManufacturingPrincipalActivity &&
    q.worldwideGrossReceiptsCents > 10000000000
def retailerListRows (src : String) (q : RetailerReport) : Plan Effect :=
  let yes := reportSupplyChain q
  ⟨src,[directRow yes "FTB must make this covered retailer or manufacturer available on the Attorney General's list.",
    directRow (q.listYear ≥ 2012) "Submit annually from eligible originals received through the previous December 31." ++
      [clause (q.listYear ≥ 2012) False (.deadline ⟨q.listYear,11,30⟩)],
    directRow yes "Include both entity identifiers.",directRow yes "Entity name.",directRow yes "California identification number."]⟩
def retailerListCase : RetailerReport := ⟨2025,⟨2023,1,1⟩,some ⟨2024,12,31⟩,true,true,10000000001⟩
theorem manufacturer_receipts_and_date :
    reportSupplyChain retailerListCase ∧
    !reportSupplyChain {retailerListCase with worldwideGrossReceiptsCents := 10000000000} ∧
    !reportSupplyChain {retailerListCase with originalReturnReceived := some ⟨2025,1,1⟩} := by decide +kernel

inductive ParentServicePurpose where
  | locateMissingOrAllegedlyAbductingParentSpouseOrFormerSpouse | enforceChildOrSpousalSupport
  | establishParentChildRelationship | locateAndReturnAbductedChild | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure ParentServiceRequest where
  material : StateReturnMaterial
  requestedByCaliforniaService : Bool
  intendedPurpose : ParentServicePurpose
  helpfulForPurpose : Bool
  disclosureUnder17505Or17506 : Bool
  obtainedUnderThisSection : Bool
  onwardMeansAndPurposeAuthorizedByFamilyCode : Bool
  deriving Repr, ToJson, FromJson
def parentDisclosure (p : ParentServiceRequest) :=
  isSubjectInformation p.material && p.requestedByCaliforniaService && p.intendedPurpose != .other &&
    p.helpfulForPurpose && p.disclosureUnder17505Or17506
def parentServiceRows (src : String) (p : ParentServiceRequest) : Plan Effect :=
  ⟨src,[directRow (parentDisclosure p) "FTB may provide assisting taxpayer return information to the California Parent Locator Service.",
    directRow p.obtainedUnderThisSection "Onward use restricted to Family Code sections 17505 and 17506." ++
    directRow (p.obtainedUnderThisSection && !p.onwardMeansAndPurposeAuthorizedByFamilyCode) "Onward disclosure barred."]⟩
def parentServiceCase : ParentServiceRequest := ⟨taxReportExample,true,.enforceChildOrSpousalSupport,true,true,true,false⟩
theorem assisting_data_has_provenance (p : ParentServiceRequest) (h : parentDisclosure p) :
    p.material.filedOrFurnishedByOrForSubject := by simp [parentDisclosure,isSubjectInformation] at h; grind

inductive JusticeRequester where
  | doj | court | californiaEnforcementAgency | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure AddressDemand where
  authority : JusticeRequester
  request : Option Date
  warrantOutstandingRepresented : Bool
  prescribed817_5Process : Bool
  registrationViolationRepresented : Bool
  pursuantTo290_9 : Bool
  deriving Repr, ToJson, FromJson
def warrantAddress (p : AddressDemand) :=
  p.request.any Date.valid && p.authority != .other && p.warrantOutstandingRepresented && p.prescribed817_5Process
def registerAddressWindow (p : AddressDemand) := p.request.any (fun d => d.valid && d.year ≥ 2005)
def registrationAddress (p : AddressDemand) :=
  registerAddressWindow p && p.authority == .doj && p.registrationViolationRepresented && p.pursuantTo290_9
def justiceAddressRows (src : String) (p : AddressDemand) : Plan Effect :=
  ⟨src,[directRow (warrantAddress p) "FTB must supply the address in the prescribed form and manner under Penal Code section 817.5.",
    directRow (registrationAddress p) "Supply the address to the Department of Justice under Penal Code section 290.9.",
    directRow (registerAddressWindow p && p.pursuantTo290_9) "Request falls within the period for subdivision (b)."]⟩
def addressDemandCase : AddressDemand := ⟨.doj,some ⟨2005,1,1⟩,false,false,true,true⟩
theorem address_requester_and_start :
    registrationAddress addressDemandCase ∧ !registrationAddress {addressDemandCase with authority := .court} ∧
    !registrationAddress {addressDemandCase with request := some ⟨2004,12,31⟩} := by decide +kernel

structure OwnReturnCopy where
  ownCopies : Bool
  electCharge : Bool
  handlingCents : Nat
  copyCents : Nat
  postageCents : Nat
  feeReceivedHere : Bool
  deriving Repr, ToJson, FromJson
def includedCopyCosts (p : OwnReturnCopy) :=
  if p.ownCopies && p.electCharge then p.handlingCents+p.copyCents+p.postageCents else 0
def returnCopyRows (src : String) (p : OwnReturnCopy) : Plan Effect :=
  ⟨src,[directRow p.ownCopies "FTB may charge. Fee must include handling, copying and postage." ++
      [clause (p.ownCopies && p.electCharge) False (.cents (includedCopyCosts p))],
    directRow p.feeReceivedHere "Handle collected fees under section 19605."]⟩
theorem fees_include_postage :
    includedCopyCosts ⟨true,true,300,400,50,true⟩ = 750 ∧ includedCopyCosts ⟨false,true,300,400,50,false⟩ = 0 :=
  by decide +kernel

inductive OrganizationPaper where
  | underlyingApplication | supportingPaper | ftbApplicationDecisionOrCorrespondence | submittedIRSApproval | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure OrganizationInspection where
  exempt23701AnyYear : Bool
  paper : OrganizationPaper
  applicationOpened : Bool
  statementRequested : Bool
  prescribedTimeAndForm : Bool
  organizationRequestsProtection : Bool
  ftbFindsTradeSecretPatentProcessWorkStyleOrApparatus : Bool
  ftbFindsBusinessHarm : Bool
  ftbFindsDefenseHarm : Bool
  deriving Repr, ToJson, FromJson
def exemptionPapers (x : OrganizationInspection) : DataSharing.Application :=
  ⟨x.exempt23701AnyYear,x.paper != .other,x.paper == .supportingPaper,
    x.ftbFindsTradeSecretPatentProcessWorkStyleOrApparatus,x.organizationRequestsProtection,
    x.ftbFindsBusinessHarm,x.ftbFindsDefenseHarm⟩
def organizationPaperRows (src : String) (x : OrganizationInspection) : Plan Effect :=
  let q := exemptionPapers x
  let allowed := DataSharing.publiclyInspectable q
  let statement := x.exempt23701AnyYear && x.applicationOpened && x.statementRequested
  ⟨src,[directRow allowed "This material is open to public inspection." ++
    directRow statement "FTB must identify the section describing the exempt organization.",
    directRow (allowed && x.prescribedTimeAndForm) "Inspect at the times and in the manner prescribed by FTB regulation.",
    directRow (x.exempt23701AnyYear && DataSharing.prevent q) "Withhold this information in supporting papers.",
    directRow (allowed || statement) "FTB may charge a reasonable amount for supplying the information."]⟩
def exemptionPaperCase : OrganizationInspection := ⟨true,.supportingPaper,true,true,true,false,true,true,true⟩
theorem public_exemption_and_redaction :
    let q := exemptionPaperCase
    !DataSharing.publiclyInspectable (exemptionPapers q) ∧
    DataSharing.publiclyInspectable (exemptionPapers {q with ftbFindsDefenseHarm := false}) ∧
    !DataSharing.publiclyInspectable (exemptionPapers {q with ftbFindsDefenseHarm := false, organizationRequestsProtection := true}) :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
