import TaxLaw.PermitAssignment
namespace TaxLaw.TraderRights
open SourceReading Procedure Merchants Lean
def triggered (effect : String) := direct (fun established : Bool => established) (fun _ => effect)
def groceries : Article "CA:7051.5" :=
  ⟨direct (fun taxableAndExemptGrocer : Bool => taxableAndExemptGrocer)
    (fun _ => "Prescribe lawful simplified reporting method(s) and apply equally")⟩
def hireDesignees : Article "CA:7052" :=
  ⟨direct (fun needed : Bool => needed)
    (fun _ => "May employ accountants, auditors, investigators, assistants and clerks. Representatives may be delegated board duties.")⟩
structure Inspection where
  seller : Bool
  retailer6015b : Bool
  consumesInStateFromRetailer : Bool
  liableUse : Bool
  examinerBoardOrAuthorizedInWriting : Bool
  hasUseTaxSaleInformation : Bool
  requiredOn : Option Date
def preserve : Article "CA:7053" :=
  ⟨direct (fun q : Inspection => q.seller || q.retailer6015b || q.consumesInStateFromRetailer)
    (fun _ => "Keep required records, receipts, invoices and pertinent papers")⟩
def audit : Article "CA:7054" :=
  ⟨direct (fun q : Inspection => (q.seller || q.liableUse) && q.examinerBoardOrAuthorizedInWriting)
    (fun _ => "May examine books, papers, records, equipment and business to verify return or determine if unfiled")⟩
def outsideData : Article "CA:7055" :=
  ⟨direct Inspection.hasUseTaxSaleInformation (fun q =>
    (q.requiredOn,"May require buyer names, addresses, price, sale date and further information"))⟩
structure LocalRecords where
  resolutionDesignatedAndRelevant : Bool
  authorizedOfficerEmployee : Bool
  resolutionCertifiesContractExamination : Bool
  disclosureRestricted : Bool
  consultingBar : Bool
  retentionBarAfterExpiry : Bool
  contractExpired : Bool
  boardBelievesDisclosureOrUseViolation : Bool
  localCollectionContractOrResolutionFunction : Bool
def maySee (x : LocalRecords) :=
  x.resolutionDesignatedAndRelevant && (x.authorizedOfficerEmployee ||
     x.resolutionCertifiesContractExamination && x.disclosureRestricted && x.consultingBar &&
        x.retentionBarAfterExpiry && !x.contractExpired)
def protectedReturns : Article "CA:7056" :=
  ⟨onFacts (fun x : LocalRecords =>
    (maySee x,x.boardBelievesDisclosureOrUseViolation,x.localCollectionContractOrResolutionFunction,
     !x.authorizedOfficerEmployee && x.contractExpired,
     "Local (b) access. Board may reasonably condition for violations. Restricted purposes. No expired contractor retention."))⟩
structure Improper where
  permittedByLaw : Bool
  administrationOfApplicableLaws : Bool
  willfulUnauthorizedInspectionOrUnwarrantedDisclosureOrUse : Bool
  known : Bool
  chargedForInspectionOrDisclosure : Bool
def breach : Article "CA:7056.5" :=
  ⟨onFacts (fun q : Improper => (q.permittedByLaw || q.administrationOfApplicableLaws,
    q.willfulUnauthorizedInspectionOrUnwarrantedDisclosureOrUse,
    q.known && q.chargedForInspectionOrDisclosure && q.willfulUnauthorizedInspectionOrUnwarrantedDisclosureOrUse,
    "Unauthorized acts a misdemeanor. Notify taxpayer when required."))⟩
def infoReward : Article "CA:7060" :=
  ⟨direct (fun linkedAgency_extraCollected : Bool × Nat => !linkedAgency_extraCollected.1)
    (fun q => (q.2/10,"Discretionary ceiling, from appropriations. Employees and contractors of tax agencies excluded."))⟩
end TaxLaw.TraderRights
