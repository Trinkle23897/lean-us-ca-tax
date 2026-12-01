import TaxLaw.ReviewFederalBasics
import TaxLaw.ProcessForTaxEvidence

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (SummonsCase summonedDocument bankRecipient costOfRecord)
inductive SummonsOrigin where
  | section7602a2 | other7602 | fuel6420e2 | fuel6421g2 | fuel6427j2 | section7612Alone | other
  deriving Repr, ToJson, FromJson, DecidableEq

def thirdPartyStatute (o : SummonsOrigin) :=
  o != .other7602 && o != .other

def feeStatute (o : SummonsOrigin) :=
  o != .section7612Alone && o != .other

inductive EvidenceItem where
  | books | papers | otherData | oralTestimonyAlone
  deriving Repr, ToJson, FromJson, DecidableEq

structure SummonedItems where
  origin : SummonsOrigin
  facts : SummonsCase
  items : List EvidenceItem
  identifiesTaxpayerOrRecordSubject : Bool
  locationInformationForRecordsProvided : Bool
  deriving Repr, ToJson, FromJson

def recordCount (x : SummonedItems) :=
  (x.items.filter (· != .oralTestimonyAlone)).length

def identifySubject (x : SummonedItems) :=
  let q := summonedDocument x.facts
  thirdPartyStatute x.origin && (match q.noticeException with
    | some .collectionAssessmentOrJudgment | some .collectionTransfereeFiduciary => true
    | none => q.identifiedAnotherSubject
    | _ => false)

def identifyTerms (x : SummonedItems) : Findings :=
  let applies := identifySubject x
  let count := recordCount x
  [give (.units "Books, papers or other data included in records" count),
   whenTrue applies (.duty "Identify taxpayer or other subject and give enough information to locate requested records"),
   whenTrue applies (.finding "Identification and locator supplied"
      (x.identifiesTaxpayerOrRecordSubject && (count == 0 || x.locationInformationForRecordsProvided)))]

def summonsExample : SummonedItems :=
  ⟨.section7602a2,bankRecipient 24,[.books,.otherData,.oralTestimonyAlone],true,true⟩

def requiredIdentification : Rule := follow "Summons authority, exceptions, materials and locator"
  identifyTerms summonsExample

theorem collection_exception_preserves_identification :
    let x := summonsExample
    identifySubject {x with facts := {x.facts with
      document := {x.facts.document with noticeException := some .collectionAssessmentOrJudgment}}} ∧
    identifySubject {x with facts := {x.facts with
      document := {x.facts.document with noticeException := some .taxpayerOrOfficerEmployee}}} = false ∧
    recordCount x = 2 := by decide +kernel

inductive EvidenceChannel where
  | districtCanvass | inspectRelevantDocuments | swornTestimonyOfPersonConcerned | summons | other
  deriving Repr, ToJson, FromJson

structure NonSummonsRequest where
  channel : EvidenceChannel
  practicableInquiryIntoTaxablePersonsOrObjects : Bool
  purposeReturnLiabilityCollectionOrRevenueOffense : Bool
  relevantOrMaterial : Bool
  deriving Repr, ToJson, FromJson

def otherAuthority (x : NonSummonsRequest) :=
  match x.channel with
  | .districtCanvass => x.practicableInquiryIntoTaxablePersonsOrObjects
  | .inspectRelevantDocuments | .swornTestimonyOfPersonConcerned =>
    x.purposeReturnLiabilityCollectionOrRevenueOffense && x.relevantOrMaterial
  | .summons | .other => false

def otherInquiry : Rule := follow "District canvass or evidence gathering under §§7601–7602"
  (fun x => [whenTrue (otherAuthority x)
    (.right "Use the authorized formal or informal procedure without limitation under §7609"),
    give (.reference "US:7601"),give (.reference "US:7602")])
  ⟨.inspectRelevantDocuments,false,true,true⟩

theorem savings_does_not_extend_to_summons :
    otherAuthority ⟨.swornTestimonyOfPersonConcerned,false,true,true⟩ ∧
    otherAuthority ⟨.summons,true,true,true⟩ = false ∧
    otherAuthority ⟨.inspectRelevantDocuments,true,true,false⟩ = false := by decide +kernel

def witnessPayment (origin : SummonsOrigin) (x : SummonsCase) :=
  if feeStatute origin && x.relevantAndAuthorized then x.appearanceFeeAndMileage + costOfRecord x else 0

def witnessCosts : Rule := follow "Summons origin, appearance fees, mileage and allowable direct record costs"
  (fun (o,x) => [test "Authority within §7610(c)" (feeStatute o),
    give (.units "Allowable appearance and record costs, dollars" (witnessPayment o x))])
  (SummonsOrigin.fuel6427j2, bankRecipient 24)

theorem proprietary_interest_removes_only_record_cost :
    witnessPayment .fuel6427j2 (bankRecipient 24) = 280 ∧
    witnessPayment .fuel6427j2 {bankRecipient 24 with subjectOwnsRecords := true} = 80 ∧
    witnessPayment .section7612Alone (bankRecipient 24) = 0 := by decide +kernel

structure AgentReport where
  irsAgentIssued : Bool
  finalReport : Bool
  receivedByChurch : Bool
  deriving Repr, ToJson, FromJson

def deemedDetermination (x : AgentReport) := x.irsAgentIssued && x.finalReport
def deemedExhaustion (x : AgentReport) := deemedDetermination x && x.receivedByChurch

def churchReport : Rule := follow "IRS agent, report finality and church's receipt"
  (fun x =>
    [test "§7428(a)(1) determination of Secretary" (deemedDetermination x),
     test "Church has exhausted administrative remedies for §§7428 and 7430" (deemedExhaustion x)])
  ⟨true,true,true⟩

theorem receipt_needed_for_exhaustion :
    deemedDetermination ⟨true,true,false⟩ ∧ deemedExhaustion ⟨true,true,false⟩ = false ∧
    deemedExhaustion ⟨true,false,true⟩ = false := by decide +kernel

structure SoftwareProtection where
  courtEnforcingSummonsForSoftware : Bool
  tradeSecret : Bool
  otherConfidentialInformation : Bool
  courtFindsOrderNecessary : Bool
  sealedByCourt : Bool
  courtDirectedOpening : Bool
  deriving Repr, ToJson, FromJson

def protectionPossible (x : SoftwareProtection) :=
  x.courtEnforcingSummonsForSoftware && (x.tradeSecret || x.otherConfidentialInformation)

def orderTerms (x : SoftwareProtection) : Findings :=
  [whenTrue (protectionPossible x) (.right "Court may receive evidence to protect the information"),
   whenTrue (protectionPossible x && x.courtFindsOrderNecessary)
     (.right "Court may issue protective orders including placing information under seal"),
   exceptWhen x.sealedByCourt x.courtDirectedOpening (.barred "Open information sealed by the court")]

def softwareOrders : Rule := follow "Enforcement proceeding, confidentiality, need and seal orders"
  orderTerms ⟨true,false,true,true,true,false⟩

theorem only_court_opens_seal :
    ((orderTerms ⟨true,false,true,true,true,false⟩).map judge)[2]? =
      some (.enacted (.barred "Open information sealed by the court")) ∧
    ((orderTerms ⟨true,false,true,true,true,true⟩).map judge)[2]? = some .excepted :=
  by decide +kernel

end TaxLaw.ReviewFederal
