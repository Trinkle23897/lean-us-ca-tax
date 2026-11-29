import TaxLaw.HearingPaths
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
def authority : Article "US:6202" :=
  ⟨direct (fun otherwiseSet : Bool => !otherwiseSet) (fun _ => "Assessment time or mode prescribed by regulation.")⟩
def recording : Article "US:6203" :=
  ⟨onFacts (fun q : Date × Bool => let (recordedAsRequired,taxpayerRequestsCopy) := q
     (recordedAsRequired,taxpayerRequestsCopy))⟩
def supplement : Article "US:6204" :=
  ⟨onFacts (fun q : Bool × Bool × Bool => let (materialDefect,withinPeriod,barred6213) := q
    materialDefect && withinPeriod && !barred6213)⟩
def excessive : Article "US:6206" :=
  ⟨direct (fun q : String × Nat × Nat => ["6416(a)(4)","6420","6421","6427","6435"].contains q.1)
    (fun (part,excess,penalty6675) => (excess+penalty6675,if part=="6427" then [4041,4081] else [4081]))⟩
def restrain : Article "US:6207" :=
  ⟨direct (fun suitAgainstAssessment : Bool => suitAgainstAssessment) (fun _ => 7421)⟩
def noAmendmentNeeded : Article "CA:19031" :=
  ⟨onFacts (fun (_requiresFederalChangeReturn : Bool) => [19031,19081])⟩
def examine : Article "CA:19032" :=
  ⟨direct (fun filed : Bool => filed) (fun _ => "Examine and determine tax as soon as practicable.")⟩
structure Proposed where
  examinationAmount : Nat
  amountDisclosed : Nat
  nonArbitraryFoundation : Bool
  reviewedReturnData : Bool
  recordsLostAfterEffortOrDestroyed : Bool
  requestedCopy : Bool
  noCopyAfterDays : Nat
  furtherTimeAllowedForCause : Bool
def readyToPropose (q : Proposed) :=
  q.examinationAmount>q.amountDisclosed && q.nonArbitraryFoundation &&
  (q.reviewedReturnData || (q.recordsLostAfterEffortOrDestroyed && q.requestedCopy &&
      q.noCopyAfterDays > (if q.furtherTimeAllowedForCause then 60 else 30)))
def proposed : Article "CA:19033" := ⟨direct readyToPropose (fun _ => "Mail proposed deficiency notice.")⟩
theorem never_arbitrary (x : Proposed) (no : x.nonArbitraryFoundation = false) :
    readyToPropose x = false := by simp [readyToPropose,no]
def additions : Article "CA:19036" :=
  ⟨direct (fun coveredInterestPenaltyOrAddition : Bool => coveredInterestPenaltyOrAddition)
    (fun _ => "May assess and collect as if deficiency.")⟩
def finalCarry : Article "CA:19043.5" :=
  ⟨direct (fun q : Bool × Bool × Nat × Nat => q.1 && !q.2.1)
    (fun (_finalAdjustedCarry,_statutoryException,revised,laterReturn) => (revised,revised != laterReturn))⟩
def adjusted : Article "CA:19052" :=
  ⟨direct (fun q : Bool × Date × List Date => q.1)
    (fun (_refundableAdjustedUnder19054,first,others) => others.foldl Remedy.laterDate first)⟩
def overpaymentClaim : Article "CA:19054" :=
  ⟨onFacts (fun q : Nat × Nat => let (overstated,amountOfOverstatementAllowed) := q
    min overstated amountOfOverstatementAllowed)⟩
structure Arithmetic where
  federalLetter : Date
  firstAbatementRequest : Option Date
  stateNoticeMailed : Bool
  holidays : List Date
  bothOrdinaryValidCorrectionsTimelinessAndExceptionsEstablished : Bool
  deriving Repr,ToJson,FromJson
structure MathEffect where
  petitionBasedOnlyOnThisNotice : Bool
  federalLastRequestAndLevyStay : Date
  mustAbateAndReassessOnlyUnderDeficiencyProcess : Bool
  caFormalProtestFromThatNotice : Bool
  caMayAssessAndCollectUnreported : Bool
  deriving Repr,ToJson,DecidableEq
def mathEffect (r : Arithmetic) (d : Date) : MathEffect :=
  ⟨false,d,r.firstAbatementRequest.any (fun k => k.stamp≤d.stamp),false,r.stateNoticeMailed⟩
def stateError : Article "CA:19051" :=
  ⟨direct Arithmetic.stateNoticeMailed (fun _ => (false,true))⟩
theorem last_day_abates (x : Arithmetic) (d : Date) (last : x.firstAbatementRequest = some d) :
    (mathEffect x d).mustAbateAndReassessOnlyUnderDeficiencyProcess = true ∧
    (mathEffect x d).petitionBasedOnlyOnThisNotice = false := by simp [mathEffect,last]
def mathNotices (x : Arithmetic) : Except String MathEffect := do
  if !x.bothOrdinaryValidCorrectionsTimelinessAndExceptionsEstablished ||
     !x.federalLetter.valid || x.federalLetter.year<2026 || !(x.holidays.all (·.valid)) ||
     x.firstAbatementRequest.any (fun d => !d.valid || d.stamp<x.federalLetter.stamp) then
    throw "Check applicable statutory notice version, error type, dates and any waiver."
  let some due := Returns.following (days 60 x.federalLetter) x.holidays | throw "Date unavailable."
  return mathEffect x due
def errorNotice (day : Nat) : Arithmetic := ⟨⟨2026,9,3⟩,some ⟨2026,11,day⟩,true,[],true⟩
end TaxLaw.Disputes
