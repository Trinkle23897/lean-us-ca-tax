import TaxLaw.MarketEvidence
namespace TaxLaw.CountyMarket
open SourceReading Procedure Merchants Lean
-- Only public-inspection and special transfer tax rules. No records
-- are read. A statutory duty to a designated officer differs from
-- making the same material public.
inductive Material where
 | ownerClaim | disabledClaim | successfulOwnerIndex
 | characteristic | requiredOther | optionalOther
 deriving DecidableEq,Repr,ToJson,FromJson
def openToPublic (k : Material) (exceptionBlocksPublic : Bool) (population : Nat) : Option Bool :=
 if exceptionBlocksPublic then some false else
 match k with
 | .ownerClaim | .disabledClaim | .optionalOther => some false
 | .successfulOwnerIndex | .characteristic => some true
 | .requiredOther => if population > 4000000 then some true else none
theorem claim_confidential (n : Nat) (x : Bool) :
 openToPublic .ownerClaim x n = some false := by cases x <;> rfl
def transferList (population1970 : Nat) (localWithinTwoYears undivided privateChangeField : Bool) :=
 population1970 ≥ 50000 && localWithinTwoYears && !undivided && !privateChangeField
def feePermitted (board requiredOrOwnerMarket developmentalOnly electronicToOwner : Bool) :=
 !(board || requiredOrOwnerMarket) && (!electronicToOwner || developmentalOnly)
structure Request where
 kind : Material
 population : Nat
 otherPublicException : Bool
 writtenDesignated11901Request : Bool
 needAndNondisclosureCertified : Bool
 otherwiseAuthorizedForCity : Bool
 idNumber : Bool
 costsCents : Nat
 deriving Repr,ToJson,FromJson
structure Terms where
 publicUnderNamedRules : Option Bool
 sendToOfficerUnder4084b : Bool
 remainsConfidentialIfReceived : Bool
 reimburseAssessorCents : Nat
 deriving DecidableEq,Repr,ToJson
def disclose (r : Request) : Terms :=
 let p := if r.idNumber then some false else openToPublic r.kind r.otherPublicException r.population
 let share := r.writtenDesignated11901Request && r.needAndNondisclosureCertified &&
              r.otherwiseAuthorizedForCity && !r.idNumber
 ⟨p, share,share && p != some true,if share then r.costsCents else 0⟩
theorem no_ssn (x : Request) (h : x.idNumber) :
 (disclose x).sendToOfficerUnder4084b = false := by simp [disclose,h]
def transfer (index ssn : Bool) : Request :=
 ⟨if index then .successfulOwnerIndex else .ownerClaim,4500000,false,true,true,true,ssn,1500⟩
def nonpublic : Article "CA:408" :=
  ⟨onFacts (fun q : Material × Bool × Nat × Bool × Bool × Bool × Nat =>
    let (kind,outsideException,population,denied408de,introducedRequested,hearingExtensionRequested,days) := q
    (openToPublic kind outsideException population,if denied408de && introducedRequested && hearingExtensionRequested then days else 0))⟩
def transferFields : Article "CA:408.1" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool =>
    let (census1970,localLastTwoYears,undivided,ownershipStatementOnly) := q
    transferList census1970 localLastTwoYears undivided ownershipStatementOnly)⟩
def largeCounty : Article "CA:408.2" :=
  ⟨direct (fun x : Request => x.population > 4000000) (fun x => (disclose x).publicUnderNamedRules)⟩
def features : Article "CA:408.3" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (keptCharacteristics,statutoryException,feeReasonablyRelated) := q
    (keptCharacteristics && !statutoryException,keptCharacteristics && !statutoryException && feeReasonablyRelated))⟩
def transferTaxRequest : Article "CA:408.4" :=
  ⟨onFacts disclose⟩
def recovery : Article "CA:409" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (board,legallyRequired,ownerMarket,developmentOrIndirect,electronicToOwner,actuallyProvided,reasonableRelation) := q
    actuallyProvided && reasonableRelation && feePermitted board (legallyRequired || ownerMarket) developmentOrIndirect electronicToOwner)⟩
def officialInspection : Article "CA:646" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (officeHours,assessesForLocalAgency) := q
    officeHours && assessesForLocalAgency)⟩
def securedCopies : Article "CA:647" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (timelyProperRequest,listedFirstClassRequest,firstMondayAugust) := q
    if !timelyProperRequest then none else some (if listedFirstClassRequest then (8,firstMondayAugust+14) else (7,1) : Nat × Nat))⟩
def unsecuredDescription : Article "CA:648" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool =>
    let (districtEligible,written,firstMondayOfMonth,primaryPlace623) := q
    if districtEligible && written then some (firstMondayOfMonth,primaryPlace623) else none)⟩
def copies : Article "CA:649" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (taxingAgency,qualifyingRoll,suppliedCost) := q
    if taxingAgency && qualifyingRoll then some suppliedCost else none)⟩
end TaxLaw.CountyMarket
