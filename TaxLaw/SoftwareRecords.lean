import TaxLaw.ThirdPartyNotice
namespace TaxLaw.Examination
open SourceReading Procedure Merchants Lean
structure Software where
  requestedTaxRelatedSource : Bool
  specifiedOffenseInquiry : Bool
  developedOrAcquiredForTaxpayerOrRelatedInternalUse : Bool
  specifiedOwnerCommunications : Bool
  requiredByAnotherCoveredProvision : Bool
  booksAndExecutableEitherInsufficient : Bool
  identifiedPartWithSpecificity : Bool
  needFoundToOutweighUnauthorizedDisclosureRisk : Bool
  foundInfeasibleWithoutExecutableAndData : Bool
  formalRequestsToTaxpayerAndOwner : Bool
  daysSinceRequests : Nat
  suppliedWithin180 : Bool
  partyAskedForHearingInCoveredEnforcement : Bool
  providedSoftwareOrRelatedMaterial : Bool
  heldInTaxpayerExamination : Bool
  developedOrAcquiredForFTBInternalUse : Bool
  deriving Repr,ToJson,FromJson
def independentException (q : Software) :=
  q.specifiedOffenseInquiry || q.developedOrAcquiredForTaxpayerOrRelatedInternalUse ||
    q.specifiedOwnerCommunications || q.requiredByAnotherCoveredProvision
def presumed (q : Software) :=
  q.foundInfeasibleWithoutExecutableAndData && q.formalRequestsToTaxpayerAndOwner &&
    180 < q.daysSinceRequests && !q.suppliedWithin180
def identifiedAndNeeded (q : Software) :=
  ((q.booksAndExecutableEitherInsufficient && q.identifiedPartWithSpecificity) || presumed q) &&
     q.needFoundToOutweighUnauthorizedDisclosureRisk
structure Restriction where
  deemedIdentificationAndEvidenceTests : Bool
  sourceDemandBarHere : Bool
  requestedJudicialHearingRequired : Bool
  retainsSafeguards : Bool
  examinationCustodyProtections : Bool
  deriving Repr,ToJson,DecidableEq
def restriction (q : Software) : Restriction :=
   ⟨presumed q,q.requestedTaxRelatedSource && !independentException q && !identifiedAndNeeded q,
    q.partyAskedForHearingInCoveredEnforcement,q.providedSoftwareOrRelatedMaterial,q.heldInTaxpayerExamination⟩
theorem safeguards_survive (x : Software) (h : independentException x)
    (k : x.providedSoftwareOrRelatedMaterial) :
    (restriction x).sourceDemandBarHere=false ∧ (restriction x).retainsSafeguards=true := by
  simp [restriction,h,k]
theorem risk_still_required (x : Software) (p : x.requestedTaxRelatedSource)
   (a : independentException x=false) (h : x.needFoundToOutweighUnauthorizedDisclosureRisk=false) :
    (restriction x).sourceDemandBarHere=true := by simp [restriction,identifiedAndNeeded,p,a,h]
def sourceDemand : Article "US:7612" := ⟨onFacts restriction⟩
def stateDemand : Article "CA:19504.5" :=
  ⟨direct (fun x : Software => !x.developedOrAcquiredForFTBInternalUse) restriction⟩
def subpoena : Article "CA:19504" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (memberSigned,priorContact19777,executiveOrDesigneeSigned,reasonableIndicationLikelyUnreported) := q
    (memberSigned || (priorContact19777 && executiveOrDesigneeSigned),"Superior Court",reasonableIndicationLikelyUnreported))⟩
structure Custody where
  us : Software
  ca : Software
  covered2025SeparateScopesAndProceduresVerified : Bool
  deriving Repr,ToJson,FromJson
structure Access where
  federal : Restriction
  california : Option Restriction
  deriving Repr,ToJson,DecidableEq
def records (x : Custody) : Except String Access := do
  if !x.covered2025SeparateScopesAndProceduresVerified || x.us.developedOrAcquiredForFTBInternalUse then
    throw "Requires independent US and CA findings for an ordinary covered 2025 examination."
  return ⟨restriction x.us,if x.ca.developedOrAcquiredForFTBInternalUse then none else some (restriction x.ca)⟩
def fileHeld (n : Nat) (weighed : Bool) : Custody :=
  let p : Software := ⟨true,false,false,false,false,false,false,weighed,true,true,n,false,true,true,true,false⟩
  ⟨p,p,true⟩
end TaxLaw.Examination
