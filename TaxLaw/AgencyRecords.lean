import TaxLaw.BoardPowers
namespace TaxLaw.DataSharing
open SourceReading Procedure Merchants Lean
inductive Nexus where
 | none | possible | indirect | direct
 deriving DecidableEq, Repr, ToJson, FromJson
structure Discovery where
  taxAdministration : Bool
  proceeding : Bool
  taxpayerParty : Bool
  possibleTaxpayerParty : Bool
  ownLiabilityUnderProcedures : Bool
  ownLiabilityUnderIncomeActs : Bool
  treatmentOfItem : Nexus
  relationToPartyTransaction : Nexus
  transactionEffectOnIssue : Nexus
  agReturnNeededForEnforcementOfCharitablePurposeOrTrust : Bool
  allOtherLimitsAuthorityPurposeAndVersionIndependentlyConfirmed : Bool
  deriving Repr, ToJson, FromJson
def proceedings (x : Discovery) :=
 x.taxAdministration && x.proceeding &&
  (x.taxpayerParty || x.ownLiabilityUnderProcedures || x.treatmentOfItem == .direct ||
   (x.relationToPartyTransaction==.direct && x.transactionEffectOnIssue==.direct))
def lawOffice (x : Discovery) :=
 x.taxAdministration &&
  (x.taxpayerParty || x.possibleTaxpayerParty || x.ownLiabilityUnderIncomeActs ||
   x.treatmentOfItem != .none ||
   (x.relationToPartyTransaction != .none && x.transactionEffectOnIssue != .none))
structure Provisions where
  disclosureInProceedingPermittedHere : Bool
  openToStateLegalRepresentatives : Bool
  additionalAttorneyGeneralInspectionHere : Bool
  deriving Repr, DecidableEq, ToJson
def compareAccess (x : Discovery) : Except String Provisions := do
 if !x.allOtherLimitsAuthorityPurposeAndVersionIndependentlyConfirmed then
   throw "Verify 2025 statutory scope, recipient, roles, exceptions, actual issue and proceeding or investigation."
 return ⟨proceedings x,lawOffice x,x.agReturnNeededForEnforcementOfCharitablePurposeOrTrust⟩
def evidence (a b : Nexus) : Discovery :=
 ⟨true,true,false,false,false,false,.none,a,b,false,true⟩
theorem different_rights (x : Discovery) (h : x.taxAdministration)
  (p : !x.taxpayerParty) (c : !x.ownLiabilityUnderProcedures)
  (a : x.treatmentOfItem = .possible) (k : x.transactionEffectOnIssue = .none) :
    lawOffice x = true ∧ proceedings x = false := by
  simp [proceedings,lawOffice,h,a,k] at *
  simp_all
def extraneous (excludedFromBusinessAffairs asksByName commercialConcern : Bool) :=
  excludedFromBusinessAffairs && asksByName && !commercialConcern
def legislativeMisuse (onwardDisclosure enforcementOfficers partCrimeDetectionOrProsecution : Bool) :=
  onwardDisclosure && !(enforcementOfficers && partCrimeDetectionOrProsecution)
theorem enforcement_only (uses : Bool) : legislativeMisuse true false uses = true := by
  simp [legislativeMisuse]
def extraMeans : Article "CA:19543" :=
  ⟨onFacts (fun q : Bool × Bool × Bool => extraneous q.1 q.2.1 q.2.2)⟩
def noCompulsion : Article "CA:19544" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_selectionStandardsOrInputs,_seriousImpairmentFound) => "No law construed to require disclosure.")⟩
def inCourt : Article "CA:19545" :=
  ⟨onFacts proceedings⟩
def committee : Article "CA:19546" :=
  ⟨direct (fun q : Bool × Bool × Bool × Bool => q.1)
     (fun (_legislativelyAppointedCommitteeRequest,particularsDisclosed,officer,coveredCrime) =>
       ("Furnishing permitted",legislativeMisuse particularsDisclosed officer coveredCrime))⟩
def reportAbuse : Article "CA:19546.5" :=
  ⟨direct (fun x : Bool × Bool × Bool => x.1 && x.2.1 && x.2.2)
    (fun (_otherwiseHasOrHadAccess,_listedLegislativeRecipient,_believesPossibleBoardMisconductMaladministrationOrAbuse) =>
       "Permitted disclosure to legislative recipient.")⟩
def legalRepresentatives : Article "CA:19547" :=
  ⟨onFacts (fun x : Discovery => (lawOffice x,x.agReturnNeededForEnforcementOfCharitablePurposeOrTrust))⟩
def manufacturerList : Article "CA:19547.5" :=
  ⟨direct (fun x : Nat × Bool => x.1 ≥ 2012 && x.2)
    (fun (reportYear,_coveredOriginalReturnsFor2011OnReceivedByPreviousDecember31) =>
        ((⟨reportYear,11,30⟩ : Date),"Supply Attorney General list with entity name and California ID."))⟩
def locator : Article "CA:19548" :=
  ⟨direct (fun x : Bool × Bool => x.1 && x.2)
    (fun (_requestedByParentLocatorService,_helpfulAndAuthorizedFamilyCodePurpose) =>
        "Permitted. Dissemination limited by Family Code 17505 and 17506.")⟩
def returnInfo : Article "CA:19549" :=
  ⟨onFacts (fun q : Bool × Bool => let (returnInformation,byOrForTaxpayer) := q
     returnInformation && byOrForTaxpayer)⟩
def address : Article "CA:19550" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
    (fun (_properPenal8175RequestOutstandingWarrant,_dojRequestWithin2909AndB) => "Must provide statutory address only.")⟩
end TaxLaw.DataSharing
