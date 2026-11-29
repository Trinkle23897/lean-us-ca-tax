import TaxLaw.AgencyRecords
namespace TaxLaw.DataSharing
open SourceReading Procedure Merchants Lean
inductive Field where
 | names | returnMail | dependentsAndAges | grossIncome | coverageMonths
 | mandatePenalty | exemptions | reconciliation | other
 deriving DecidableEq, ToJson, FromJson, Repr
def four : List Field := [.names,.returnMail,.dependentsAndAges,.grossIncome]
def eight : List Field := four ++ [.coverageMonths,.mandatePenalty,.exemptions,.reconciliation]
structure Exchange where
  properAgreementOrDataInterface : Bool
  purposeNotification100720 : Bool
  specificNotificationUnderB : Bool
  failedRequiredCoverageReporting : Bool
  failedRequiredReconciliation : Bool
  receivedRequiredAuthorization18543 : Bool
  receivedRequiredInformation18543 : Bool
  requestedIndividualReturnFields : List Field
  allRecipientPurposeVersionPrivacyAndFieldFactsConfirmed : Bool
  deriving Repr, ToJson, FromJson
def fromFailure (x : Exchange) := x.properAgreementOrDataInterface && x.purposeNotification100720 &&
   (x.failedRequiredCoverageReporting || x.failedRequiredReconciliation)
def fromAuthorization (x : Exchange) := x.properAgreementOrDataInterface && x.purposeNotification100720 &&
 x.specificNotificationUnderB && x.receivedRequiredAuthorization18543 && x.receivedRequiredInformation18543
def permitted (x : Exchange) := if fromFailure x then eight else if fromAuthorization x then four else []
theorem narrower (x : Exchange) (h : fromFailure x=false) :
   Field.mandatePenalty ∉ permitted x := by
  simp only [permitted,h,Bool.false_eq_true,↓reduceIte]
  split <;> simp [four]
theorem limited (x : Exchange) : Field.other ∉ permitted x := by
  unfold permitted
  split <;> simp [eight,four]
structure Scope where
  disclosureRequiredForFailure : Bool
  disclosureRequiredForOptIn : Bool
  permittedIndividualFieldTypes : List Field
  allRequestedFieldsWithinCombinedScope : Bool
  deriving Repr,ToJson,DecidableEq
def coverageAccess (x : Exchange) : Except String Scope := do
  if !x.allRecipientPurposeVersionPrivacyAndFieldFactsConfirmed ||
      (x.specificNotificationUnderB && !x.purposeNotification100720) ||
      x.requestedIndividualReturnFields.isEmpty then
    throw "Verify exchange as recipient, each legal purpose, secure process and requested individual-return categories."
  let fields := permitted x
  return ⟨fromFailure x,fromAuthorization x,fields,x.requestedIndividualReturnFields.all fields.contains⟩
def sharing (failed auth : Bool) (key : Field) : Exchange :=
 ⟨true,true,true,failed,false,auth,auth,[key],true⟩
def coverageFailure : Article "CA:19548.8" :=
  ⟨direct fromFailure (fun _ => eight)⟩
def optIn : Article "CA:19548.9" :=
  ⟨direct fromAuthorization (fun _ => four)⟩
def benefitCheck : Article "CA:19548.5" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && q.2.2)
    (fun (_coveredRecipientRequestAndPurpose,_agreementOrInterface,_necessaryOrDemographicOrRefund) =>
       "May disclose subject to ongoing state and federal privacy and security.")⟩
def publicHealth : Article "CA:19548.2" :=
  ⟨direct (fun specifiedPublicHealthExchange : Bool => specifiedPublicHealthExchange)
   (fun _ => "Preserve confidentiality. Annual confidentiality agreement before access. Return or destroy received information after exchange.")⟩
def tuition : Article "CA:19548.3" :=
  ⟨direct (fun x : Bool × Nat => x.1)
     (fun (_coveredParticipantInfoReceived,latestAvailableYear) =>
       (latestAvailableYear,"FTB supplies federal and state AGI, name, birth date and identifier. Return or destroy received records after exchange."))⟩
def juries : Article "CA:19548.4" :=
  ⟨direct (fun residentStateFilerCCP197 : Bool => residentStateFilerCCP197)
   (fun _ => "Annual jury pool list to county jury commissioner.")⟩
end TaxLaw.DataSharing
