import TaxLaw.RelatedAssessmentLimits
import TaxLaw.DerivativeAssessment
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open Remedy (Expiry)

inductive SecondaryBasis where
  | otherStatutoryLiability | propertyAtLaw | propertyInEquity | estatePart10 | none
  deriving Repr, DecidableEq, ToJson, FromJson
inductive LiabilityStep where
  | extend (through : Date) (bothConsentedInWriting : Bool)
  | collectionSuit (againstTaxpayerOrImmediatePredecessor : Bool) (returnOfExecution : Option Date)
  deriving Repr, ToJson, FromJson
inductive ReceiverChain where
  | direct | throughPredecessor (expires : Option Date)
  deriving Repr, DecidableEq, ToJson, FromJson
structure SecondaryObligation where
  taxpayer : DeficiencyIssue
  taxpayerIsTransferee : Bool
  personDistinctFromTaxpayer : Bool
  taxUnderPart10Or11 : Bool
  basis : SecondaryBasis
  arose : Date
  succession : ReceiverChain
  underlyingCollectionExpires : Option Date
  npa19033Mailed : Option Date
  remediesExercised : List (Nat × PendingPeriod)
  stepsTaken : List (Date × LiabilityStep)
  liabilityCapCents : Nat
  returnTaxCents : Nat
  deficiencyCents : Nat
  interestAndOtherAdditionsCents : Nat
  paidCents : Nat
  deriving Repr, ToJson, FromJson
def secondaryPerson (q : SecondaryObligation) :=
  q.personDistinctFromTaxpayer && q.taxUnderPart10Or11 && q.basis != .none
def propertyRecipient (q : SecondaryObligation) :=
  secondaryPerson q && (q.basis == .propertyAtLaw || q.basis == .propertyInEquity)
def estateFiduciary (q : SecondaryObligation) :=
  secondaryPerson q && q.basis == .estatePart10
def otherSecondary (q : SecondaryObligation) :=
  secondaryPerson q && q.basis == .otherStatutoryLiability && !q.taxpayerIsTransferee
def outstandingSecondary (q : SecondaryObligation) :=
  min q.liabilityCapCents (q.returnTaxCents+q.deficiencyCents+q.interestAndOtherAdditionsCents-q.paidCents)
def underlyingExpiry (q : SecondaryObligation) : Option Expiry := do
  if estateFiduciary q then
    let expires ← q.underlyingCollectionExpires
    guard expires.valid
    return .finite (Disputes.originalPeriod q.arose (.fiduciary q.arose expires))
  let root ← noticePeriod q.taxpayer
  if otherSecondary q then return root
  guard (propertyRecipient q)
  match q.succession with
  | .direct =>
    let .finite d := root | return root
    return .finite (Disputes.originalPeriod d .initial)
  | .throughPredecessor endDay =>
    let predecessor ← endDay
    guard predecessor.valid
    match root with
    | .finite d => return .finite (Disputes.originalPeriod d (.next predecessor))
    | .noGeneralLimit => return .finite (Procedure.months predecessor 12)
    | .awaitsInformation => none
def derivativeStops (q : SecondaryObligation) (asOf : Date) :=
  if estateFiduciary q || (otherSecondary q && q.npa19033Mailed.isNone) then [] else
  q.remediesExercised.filterMap fun (sec,p) => do
    guard ([19041,19045,19048].contains sec)
    let span ← suspensionUntil p 0 asOf
    if otherSecondary q then
      let n ← q.npa19033Mailed
      guard (n.stamp < asOf.stamp && civilDay n + 1 < span.afterLast)
      return {span with first := max span.first (civilDay n + 1)}
    return span
theorem fiduciary_not_transferee_suspension (q : SecondaryObligation) (asOf : Date)
    (fid : estateFiduciary q) : derivativeStops q asOf = [] := by simp [derivativeStops,fid]
structure SecondaryPeriod where
  fromDay : Nat
  nominal : Expiry
  agreement : Option Date
  executionRule : Bool
  deriving Repr, DecidableEq
def availableSecondaryPeriod (q : SecondaryObligation) (s : SecondaryPeriod) (onDate : Date) : Option Expiry := do
  let .finite d := s.nominal | return s.nominal
  let result := runSuspensions s.fromDay (civilDay d) (derivativeStops q onDate)
  if result.unresolved then return .awaitsInformation
  let through := California.Statute.plusDays (result.last-civilDay d) d
  return .finite (← withClosures through q.taxpayer.facts.holidayClosures)
def changeSecondaryPeriod (q : SecondaryObligation) (s : SecondaryPeriod)
    (step : Date × LiabilityStep) : Option SecondaryPeriod := do
  let today := q.taxpayer.facts.asOf
  let onDate := step.1
  guard onDate.valid
  if today.stamp < onDate.stamp || otherSecondary q then return s
  let current ← availableSecondaryPeriod q s onDate
  if !periodStillOpen onDate current then return s
  match step.2 with
  | .extend through signed =>
    guard through.valid
    if !signed || through.stamp ≤ onDate.stamp then return s
    let .finite d := current | none
    if d.stamp ≥ through.stamp then return s
    return ⟨civilDay onDate+1,.finite through,some through,s.executionRule⟩
  | .collectionSuit correctDefendant execution =>
    if !correctDefendant || !propertyRecipient q || q.succession == .direct then return s
    guard (execution.all (fun d => d.valid && onDate.stamp ≤ d.stamp))
    let done := execution.filter (fun d => d.stamp ≤ today.stamp)
    let some finished := done | return ⟨civilDay onDate,.awaitsInformation,s.agreement,true⟩
    let untilDay := Remedy.withConsent (Procedure.months finished 12) s.agreement
    return ⟨civilDay finished+1,.finite untilDay,s.agreement,true⟩
def secondaryPeriod (q : SecondaryObligation) : Option SecondaryPeriod := do
  let events := q.stepsTaken
  guard (q.taxpayer.facts.asOf.valid && q.arose.valid && q.arose.stamp ≤ q.taxpayer.facts.asOf.stamp &&
    q.npa19033Mailed.all Date.valid && q.remediesExercised.all (fun r => validPendingPeriod r.2) &&
    (events.zip events.tail).all (fun (a,b) => a.1.stamp ≤ b.1.stamp))
  let original ← underlyingExpiry q
  events.foldlM (changeSecondaryPeriod q) ⟨civilDay q.arose,original,none,false⟩
def fullSecondaryEnd (q : SecondaryObligation) :=
  (secondaryPeriod q).bind (fun s => availableSecondaryPeriod q s q.taxpayer.facts.asOf)

def successiveTaxLiability : SecondaryObligation :=
  ⟨{revisedNpa with facts := {npaFacts with asOf := ⟨2031,10,1⟩}},false,true,true,.propertyAtLaw,
     ⟨2027,3,1⟩,.throughPredecessor (some ⟨2031,5,1⟩),none,some ⟨2028,2,28⟩,
     [(19041,⟨⟨2028,3,1⟩,some ⟨2028,3,3⟩⟩)],
     [(⟨2031,4,17⟩,.collectionSuit true (some ⟨2031,7,2⟩)),(⟨2031,9,1⟩,.extend ⟨2034,1,1⟩ true)],
     60000,17000,48000,3300,12000⟩
def otherSecondaryExample : SecondaryObligation :=
  {successiveTaxLiability with basis := .otherStatutoryLiability,stepsTaken := [],succession := .direct}
theorem secondary_sequence_including_execution :
    let q := successiveTaxLiability
    fullSecondaryEnd {q with stepsTaken := []} = some (.finite ⟨2031,4,18⟩) ∧
    fullSecondaryEnd {q with stepsTaken := q.stepsTaken.take 1} = some (.finite ⟨2032,7,2⟩) ∧
    fullSecondaryEnd q = some (.finite ⟨2034,1,1⟩) ∧
    fullSecondaryEnd {q with succession := .direct} = some (.finite ⟨2029,4,18⟩) ∧
    fullSecondaryEnd {q with succession := .throughPredecessor none} = none ∧
    fullSecondaryEnd {otherSecondaryExample with npa19033Mailed := some ⟨2028,3,2⟩} =
      some (.finite ⟨2028,4,16⟩) := by decide +kernel
end TaxLaw.StateProcedureLaw
