import TaxLaw.HearingOfficer
namespace TaxLaw.CountyEqualization
open SourceReading Procedure Merchants Lean
def enoughMembers (representatives : List Nat) :=
 representatives.length≥2 && representatives.all (·>0) && representatives.sum≥3
def termsOk (expirations : List Nat) :=
 expirations.all (fun year => expirations.count year ≤ 2)
def active (year : Nat) := year ≥ 2018 && year < 2028
structure Multicounty where
 year : Nat
 representativesByCounty : List Nat
 eachCountyOrdinanceYears : List Nat
 memberEndDates : List Nat
 jan2017EligibilityAndTrainingVerified : Bool
 electedSupervisorOrAlternate : Bool
 aspiringCountyOrdainedAfterVote : Bool
 approvalCount : Nat
 withdrawalOrdainedAndResolved : Bool
 yearsNoticeAtWithdrawal : Nat
 priorCaseUndecidedAtTermination : Bool
 deriving ToJson,FromJson,Repr
structure Geography where
 operatingUnderSnapshot : Bool
 localDisplaced : Bool
 addCounty : Bool
 withdrawalProper : Bool
 unfinishedToOriginCounty : Bool
 deriving ToJson,Repr,DecidableEq
def majority (approvals counties : Nat) := approvals≤counties && approvals*2>counties
def multiResult (q : Multicounty) :=
 let n := q.representativesByCounty.length
 let activeBoard := active q.year && enoughMembers q.representativesByCounty &&
  n == q.eachCountyOrdinanceYears.length && q.eachCountyOrdinanceYears.all (·≥4) &&
  q.memberEndDates.length == q.representativesByCounty.sum && termsOk q.memberEndDates &&
  q.jan2017EligibilityAndTrainingVerified && !q.electedSupervisorOrAlternate
 let withdrawal := activeBoard && q.withdrawalOrdainedAndResolved && q.yearsNoticeAtWithdrawal≥2
 Geography.mk activeBoard activeBoard
  (activeBoard && q.aspiringCountyOrdainedAfterVote && majority q.approvalCount n)
  withdrawal (withdrawal && q.priorCaseUndecidedAtTermination)
theorem frozen_membership (q : Multicounty)
  (h : q.jan2017EligibilityAndTrainingVerified=false) : (multiResult q).localDisplaced=false := by
 simp [multiResult,h]
def pact (approvals : Nat) : Multicounty :=
 ⟨2025,[2,1],[5,4],[20260901,20260901,20270901],true,false,true,approvals,true,2,true⟩
def jointAuthorized : Article "CA:1750" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (countyCount,proceduralLaw) := q
    countyCount≥2 && proceduralLaw)⟩
def participants : Article "CA:1751" :=
  ⟨onFacts (fun agreementByOrdinance : List Nat => agreementByOrdinance.eraseDups.length≥2)⟩
def exclusive : Article "CA:1752" :=
  ⟨onFacts multiResult⟩
def minimumTerm : Article "CA:1752.1" :=
  ⟨onFacts (fun ordainedYears : List Nat => ordainedYears.length≥2 && ordainedYears.all (·≥4))⟩
def uniformRules : Article "CA:1752.2" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (participants,requiredToFacilitateAndUnify) := q
    participants && requiredToFacilitateAndUnify)⟩
def defaultArticles : Article "CA:1752.3" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (start,relevantToFunctions,specificOverride) := q
    [1601,1620,1636,1642].contains start && relevantToFunctions && !specificOverride)⟩
def remote : Article "CA:1752.4" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (followsChapter,andLocalRules) := q
    followsChapter && andLocalRules)⟩
def representation : Article "CA:1753" :=
  ⟨onFacts enoughMembers⟩
def stagger : Article "CA:1753.1" :=
  ⟨onFacts (fun q : Bool × Bool × List Nat =>
    let (meet2017Qualifications,training2017,endDates) := q
    meet2017Qualifications && training2017 && termsOk endDates)⟩
def supervisorExclusion : Article "CA:1753.2" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (memberOrAlternate,currentSupervisor) := q
    !(memberOrAlternate && currentSupervisor))⟩
def superiorWhere : Article "CA:1753.3" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (challengeByAssessorOrAssessee,propertyJudicialCounty) := q
    if challengeByAssessorOrAssessee then some propertyJudicialCounty else none)⟩
def leadClerk : Article "CA:1754" :=
  ⟨onFacts (fun q : Nat × Option Nat × Bool =>
    let (originCounty,singleAppointed,sharesCosts) := q
    (singleAppointed.getD originCounty,singleAppointed.isNone || sharesCosts))⟩
def accession : Article "CA:1755" :=
  ⟨onFacts (fun q : Nat × Nat × Bool =>
    let (current,favorableResolutions,subsequentOrdinance) := q
    current≥2 && majority favorableResolutions current && subsequentOrdinance)⟩
def reversion : Article "CA:1755.1" :=
  ⟨onFacts (fun q : Multicounty => (multiResult q).unfinishedToOriginCounty)⟩
def sunset : Article "CA:1756" :=
  ⟨onFacts active⟩
end TaxLaw.CountyEqualization
