import TaxLaw.UnnoticedIncrease
namespace TaxLaw.CountyMarket
open SourceReading Procedure Merchants Lean
structure Joined where
 spansDistrictBoundary : Bool
 contiguousSameOwner : Bool
 candidateFullValue : Nat
 singleHome : Bool
 totalSquareFeet : Nat
 deriving Repr,ToJson,FromJson
structure Permission where
 defaultSeparate : Bool
 joinToHighestAssessed : Bool
 joinSmallestToLargest : Bool
 deriving Repr,ToJson,DecidableEq
def combination (q : Joined) : Permission :=
 ⟨q.spansDistrictBoundary,q.contiguousSameOwner && q.candidateFullValue<50000,
   q.contiguousSameOwner && q.singleHome && q.totalSquareFeet≤45000⟩
theorem different_owners (x : Joined) (h : !x.contiguousSameOwner) :
 (combination x).joinToHighestAssessed=false ∧ (combination x).joinSmallestToLargest=false := by
 simp at h
 simp [combination,h]
def neighbors (small area : Nat) : Joined := ⟨true,true,small,true,area⟩
def defaultEntry : Article "CA:568" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (taxDefaulted,formerStateDeedException) := q
    (if taxDefaulted then some "secured roll in assessee name" else none, if formerStateDeedException then some "assess disregarding deed" else none))⟩
def coverage : Article "CA:601" :=
  ⟨onFacts (fun q : List Nat × List Nat =>
    let (due,onRoll) := q
    due.all onRoll.contains)⟩
def totalTaxable : Article "CA:602" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat × Nat × Nat =>
    let (land,improvements,otherPartyImprovements,rights,tangiblePersonal,_intangibles) := q
    land+improvements+otherPartyImprovements+rights+tangiblePersonal)⟩
def districtLines : Article "CA:606" :=
  ⟨onFacts combination⟩
def split : Article "CA:607" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (landAssessed,improvementsAssessed) := q
    (landAssessed,improvementsAssessed))⟩
def entry : Article "CA:607.5" :=
  ⟨onFacts (fun q : Bool × String =>
    let (separateMineOrMineral,wording) := q
    separateMineOrMineral && ["mining rights","mineral rights"].contains wording)⟩
def sameAssessee : Article "CA:608" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (same,oppositeLand) := q
    !same || oppositeLand)⟩
def improvementLiability : Article "CA:609" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (landExempt,improvementsTaxable,value) := q
    if landExempt && improvementsTaxable then some ((0:Nat),value,false) else none)⟩
def addition : Article "CA:610" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (described,claimsWantsAssessment) := q
    described && claimsWantsAssessment)⟩
def absentOwner : Article "CA:611" :=
  ⟨onFacts (fun q : Option String × Bool × Option String =>
    let (known,real,recorder) := q
    known.getD (if real then recorder.getD "unknown owners" else "unknown owners"))⟩
def representative : Article "CA:612" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (statutoryRepresentative,designated,enteredSeparately) := q
    !statutoryRepresentative || (designated && enteredSeparately))⟩
def harmlessNameError : Article "CA:613" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (realEstate,unsecured,reasonablyIdentifiable) := q
    realEstate || (unsecured && reasonablyIdentifiable))⟩
def entryDefault : Article "CA:614" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (taxDefaulted,declared) := q
    if taxDefaulted then some declared else none)⟩
def indexToCollector : Article "CA:615" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (indexPrescribedComplete,delivered,extendedRollDelivery) := q
    indexPrescribedComplete && delivered.stamp ≤ extendedRollDelivery.stamp)⟩
def swornCompletion : Article "CA:616" :=
  ⟨onFacts (fun q : Nat × Date × Bool =>
    let (yr,completed,affidavit) := q
    completed.valid && affidavit && completed.stamp ≤ yr*10000+701)⟩
def giveAuditor : Article "CA:617" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (completed,deliveredAsSoon) := q
    !completed || deliveredAsSoon)⟩
def alternativeLayout : Article "CA:618" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (machinePrepared,boardPrescribed) := q
    machinePrepared && boardPrescribed)⟩
def lease : Article "CA:623" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (leasedPersonalLocalSameTaxpayer,noContraryEvidence,primaryCountyPlace) := q
    (leasedPersonalLocalSameTaxpayer,if leasedPersonalLocalSameTaxpayer && noContraryEvidence then some primaryCountyPlace else none))⟩
end TaxLaw.CountyMarket
