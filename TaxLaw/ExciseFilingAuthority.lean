import TaxLaw.ExciseCollectionSafeguards

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def emergencyDates (e : Procedure.Emergency) :=
  e.issued.valid && e.decision.valid && e.originalDue.valid &&
    e.endedExclusive.all (fun d => d.valid && e.issued.stamp < d.stamp)
def actualExtension (e : Procedure.Emergency) :=
  emergencyDates e && e.agencyExtendedUntil.all Date.valid &&
    (Procedure.branch Procedure.emergency e).requestWaivedHere
def extensionRows (src object : String) (e : Procedure.Emergency) : Plan Effect :=
  let allowed := emergencyDates e && Procedure.mayExtend e
  let granted := actualExtension e
  ⟨src,[
    [clause allowed False (.instruction ("May extend an affected report, return or " ++ object ++ " payment by up to three months.")),
     clause allowed False (.deadline (Procedure.months e.originalDue 3)),
     clause granted False (.deadline ((Procedure.branch Procedure.emergency e).actualDue)),
     clause (!emergencyDates e || (e.agencyExtendedUntil.isSome && !granted)) False
        (.review "Check the proclamation, covered area, period of authority and agency's actual extension.")],
    directRow granted "No separate extension request required for the affected area.",
    directRow (emergencyDates e && Procedure.window e)
       "Decision within both the first 12 months and the duration of the proclamation."]⟩
theorem grant_needed_for_request_waiver :
    Procedure.mayExtend (Procedure.spring false) ∧ actualExtension (Procedure.spring false) = false ∧
    actualExtension (Procedure.spring true) ∧
    actualExtension {Procedure.spring true with agencyExtendedUntil := some ⟨2025,5,1⟩} = false := by
  decide +kernel

structure TransferFailure where
  failedToPayByRequiredTransfer : Bool
  penaltyAuthority : String
  cause : Procedure.Cause
  deriving Repr, ToJson, FromJson
def eftRelief (ref : String) (t : TransferFailure) :=
  t.failedToPayByRequiredTransfer && t.penaltyAuthority == ref ++ "(e)" && Procedure.excused t.cause
def transferFailureRows (src ref : String) (t : TransferFailure) : Plan Effect :=
  ⟨src,[[clause (eftRelief ref t) False (.instruction ("Relieve the §" ++ ref ++ "(e) penalty.")),
     clause (Procedure.filingOutstanding t.cause) False
       (.instruction "Submit the supporting facts to the agency under penalty of perjury.")]]⟩
theorem neglect_blocks_transfer_relief (ref : String) (t : TransferFailure)
    (h : t.cause.willfulNeglect) : eftRelief ref t = false := by
  simp [eftRelief,Procedure.excused,h]

structure ElectronicDocument where
  requiredUnderPart : Bool
  electronicallyFiled : Bool
  prescribedFormAndAuthentication : Bool
  byTaxpayer : Bool
  normallySignable : Bool
  approvingWriting : Bool
  consentAndAuthorizationExecutedAndDelivered : Bool
  coversFederalReturn4841012Under6103 : Bool
  approvalRescinded : Bool
  deriving Repr, ToJson, FromJson
def signedOriginal (f : ElectronicDocument) :=
  f.electronicallyFiled && f.byTaxpayer && f.normallySignable && f.prescribedFormAndAuthentication
def federalSubstitute (allowed : Bool) (f : ElectronicDocument) :=
  allowed && f.approvingWriting && !f.approvalRescinded &&
    f.consentAndAuthorizationExecutedAndDelivered && f.coversFederalReturn4841012Under6103
def electronicRows (src : String) (fuel : Bool) (f : ElectronicDocument) : Plan Effect :=
  let base := [
    [clause (f.requiredUnderPart && f.electronicallyFiled) (federalSubstitute fuel f)
      (Effect.instruction "File and authenticate by a method or form prescribed by the agency.")],
    directRow (signedOriginal f) "Despite other law, treat as a signed, valid original, including agency reproduction on paper.",
    directRow f.electronicallyFiled "Electronic media include modem, magnetic media, optical disk, facsimile and telephone, among others."]
  let fuelReport := [
    clause (federalSubstitute fuel f) False
      (Effect.instruction "Approved authorization for IRS disclosure of the §48.4101-2 return under IRC §6103 may satisfy (a)."),
    clause f.approvingWriting False (.instruction "The agency may withdraw approval in its sole discretion and require the reports under (a).")]
  ⟨src,if fuel then base ++ [fuelReport] else base⟩
theorem withdrawal_ends_substitute (f : ElectronicDocument) :
    federalSubstitute true {f with approvalRescinded := true} = false := by simp [federalSubstitute]

structure InformationUse where
  returnChapter : Nat
  inPreparationOrRelatedBusiness : Bool
  preparesForAnotherForPay : Bool
  informationFurnishedForPreparation : Bool
  knowingOrRecklessDisclosure : Bool
  knowingOrRecklessUseBeyondPreparation : Bool
  disclosureByConsent : Bool
  disclosureBySubpoenaCourtOrderOrCompulsion : Bool
  lawOtherwiseProvides : Bool
  convicted : Bool
  deriving Repr, ToJson, FromJson
def consented (q : InformationUse) :=
  q.disclosureByConsent || q.disclosureBySubpoenaCourtOrderOrCompulsion
def subjectPreparer (ch : Nat) (q : InformationUse) :=
  q.returnChapter == ch && (q.inPreparationOrRelatedBusiness || q.preparesForAnotherForPay) &&
    q.informationFurnishedForPreparation
def misuse (ch : Nat) (q : InformationUse) :=
  subjectPreparer ch q && Procedure.prohibited
   ⟨toString ch,true,q.knowingOrRecklessDisclosure,q.knowingOrRecklessUseBeyondPreparation,
    consented q,q.lawOtherwiseProvides,q.convicted⟩
def preparerRows (src : String) (chapter : Nat) (scope : String) (q : InformationUse) : Plan Effect :=
  let covered := subjectPreparer chapter q
  let violation := misuse chapter q
  ⟨src,[
    [clause violation False (.instruction ("Misdemeanor for misuse of information relating to " ++ scope ++ " returns.")),
     clause (violation && q.convicted) False
       (.instruction "Fine up to $1,000, imprisonment up to one year, or both, plus costs of prosecution.")],
    [clause (covered && q.knowingOrRecklessDisclosure) (q.lawOtherwiseProvides || consented q)
      (.instruction "Prohibited disclosure.")],
    [clause (covered && q.knowingOrRecklessUseBeyondPreparation) q.lawOtherwiseProvides
      (.instruction "Prohibited use beyond preparing or assisting in preparing the return.")],
    directRow (covered && consented q) "Consent or compulsory legal process excepts the authorized disclosure."]⟩
def secondaryUse (ch : Nat) : InformationUse := ⟨ch,false,true,true,true,true,true,false,false,true⟩
theorem disclosure_consent_cannot_excuse_use :
    misuse 4 (secondaryUse 4) ∧
    misuse 4 {secondaryUse 4 with knowingOrRecklessUseBeyondPreparation := false} = false ∧
    misuse 6 (secondaryUse 4) = false := by decide +kernel

structure NoticeProof where
  requiredByPart : Bool
  authorityOrEmployeeCertificate : Bool
  attestsMailingOrPersonalService : Bool
  administrativeOrJudicialProceeding : Bool
  providedToBeMailedOrServed : Bool
  specialMethodRequired : Bool
  deriving Repr, ToJson, FromJson
def evidenceOfNotice (p : NoticeProof) :=
  p.requiredByPart && p.authorityOrEmployeeCertificate &&
    p.attestsMailingOrPersonalService && p.administrativeOrJudicialProceeding
def serviceRows (src : String) (p : NoticeProof) : Plan Effect :=
  ⟨src,[[clause (evidenceOfNotice p) False
     (.instruction "Certificate is prima facie evidence of fact and regularity of mailing or personal service."),
    clause p.providedToBeMailedOrServed p.specialMethodRequired
     (.instruction "May mail or serve personally in the manner of a deficiency notice.")]]⟩
def articleService (src : String) (mandatory requiredByArticle : Bool) : Plan Effect :=
  ⟨src,[directRow requiredByArticle (if mandatory then "Must serve in the manner of a deficiency notice."
                                     else "May serve in the manner of a deficiency notice.")]⟩
theorem certificate_requires_official (p : NoticeProof) :
    evidenceOfNotice {p with authorityOrEmployeeCertificate := false} = false := by simp [evidenceOfNotice]

inductive EstimateItem where
  | estimate | determination | tax | interest | penalty
  deriving Repr, DecidableEq, ToJson, FromJson
structure EstimateNotice where
  determinationMade : Bool
  promptWritingToProperRecipient : Bool
  deficiencyService : Bool
  contents : List EstimateItem
  deriving Repr, ToJson, FromJson
def estimateComplete (items : List EstimateItem) (d : EstimateNotice) :=
  d.promptWritingToProperRecipient && d.deficiencyService && items.all d.contents.contains
-- Preserve the original wire spelling without invoking the JSON
-- serializer inside a proof-relevant decision.
def estimateName : EstimateItem → String
  | .estimate => "\"estimate\""
  | .determination => "\"determination\""
  | .tax => "\"tax\""
  | .interest => "\"interest\""
  | .penalty => "\"penalty\""
def estimateText (items : List EstimateItem) :=
  "[" ++ String.intercalate "," (items.map estimateName) ++ "]"
theorem estimate_requirements_text :
    estimateText [.estimate,.determination,.penalty] = "[\"estimate\",\"determination\",\"penalty\"]" ∧
    estimateText [.estimate,.tax,.interest,.penalty] = "[\"estimate\",\"tax\",\"interest\",\"penalty\"]" :=
  by decide +kernel
def estimateRows (src recipient ref : String) (items : List EstimateItem) (d : EstimateNotice) : Plan Effect :=
  ⟨src,[[clause d.determinationMade False (.instruction ("Promptly notify the " ++ recipient ++
     " in writing by deficiency service " ++ ref ++ ", specifying " ++ estimateText items ++ ".")),
    clause (d.determinationMade && !estimateComplete items d) False
      (.review "Correct timing, recipient, content, or form and service of notice.")]]⟩
theorem fuel_estimate_omitting_interest :
    let d : EstimateNotice := ⟨true,true,true,[.estimate,.tax,.penalty]⟩
    estimateComplete [.estimate,.tax,.penalty] d ∧
    estimateComplete [.estimate,.tax,.interest,.penalty] d = false := by decide +kernel

end TaxLaw.StateProcedureLaw
