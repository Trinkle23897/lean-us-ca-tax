import TaxLaw.ReviewEvidence
import TaxLaw.SpecificCivilAssessments
import TaxLaw.GrowthElection
import TaxLaw.TieOfClaims
import TaxLaw.BusinessDays

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)

structure ElectionHousehold where
  link : OrdinaryBase.Link
  youngerThanTaxpayerOrJointSpouse : Bool
  disability : OrdinaryBase.Disability
  study : OrdinaryBase.Study
  daysSharingHomeIncludingTemporaryAbsences : Nat
  ownSupport : Nat
  totalSupport : Nat
  jointFiling : OrdinaryBase.Joint152
  claimants : ParentLaw.Priority
  unresolvedCustodyReleaseOrSpecialAbsence : Bool
  deriving Repr, ToJson, FromJson

/-- Calendar-year §152(c) household test. For a newborn, compare only
    days from birth through year end. Household days include credited absences. -/
def householdChild (born : Date) (year : Nat) (h : ElectionHousehold) : Option Bool := do
  guard (born.valid && born.year ≤ year && !h.unresolvedCustodyReleaseOrSpecialAbsence)
  let first := if born.year == year then born else ⟨year,1,1⟩
  let days := civilDay ⟨year+1,1,1⟩ - civilDay first
  guard (h.daysSharingHomeIncludingTemporaryAbsences ≤ days && h.ownSupport ≤ h.totalSupport)
  let age := OrdinaryBase.qualifyingAge (year-born.year) h.youngerThanTaxpayerOrJointSpouse h.study h.disability
  let home := decide (2*h.daysSharingHomeIncludingTemporaryAbsences > days)
  if OrdinaryBase.basicChild h.link home age h.ownSupport h.totalSupport h.jointFiling
    then ParentLaw.tiebreak h.claimants else return false

inductive PriorElection where
  | noPrior | madeButNotProcessed | processed
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Disregard where
  | none | careless | reckless | intentional
  deriving Repr, ToJson, FromJson, DecidableEq

structure ElectionConduct where
  causedByFraud : Bool
  failureToMakeReasonableAttemptCausedElection : Bool
  disregardCausingElection : Disregard
  deriving Repr, ToJson, FromJson

def negligentElection (c : ElectionConduct) :=
  c.failureToMakeReasonableAttemptCausedElection || c.disregardCausingElection != .none

structure PilotFiling where
  made6434Election : Bool
  filedOn : Date
  born : Date
  citizen : Bool
  previous : PriorElection
  ssnQualifiesUnder24h7Bi : Bool
  ssnIncludedWithElection : Bool
  ssnIssued : Option Date
  /-- Facts anticipated at election and actual election-year facts are distinct. -/
  anticipated : Option ElectionHousehold
  actual : Option ElectionHousehold
  conduct : Option ElectionConduct
  deriving Repr, ToJson, FromJson

/-- Proposed §301.6434-1(b)(1)(iv),(5) tests issuance before election.
    Inclusion with the election is a separate §6434(e)(1) payment condition. -/
def childIdentifier (p : PilotFiling) : Option Bool := do
  if !p.ssnQualifiesUnder24h7Bi then return false
  let d ← p.ssnIssued
  guard (d.valid && p.born.stamp ≤ d.stamp)
  return d.stamp < p.filedOn.stamp

/-- The text of §6434(c) and the March 2026 proposed administrative
    definition differ on prospective facts, SSN and a prior unprocessed filing. -/
def childForPilot (administrative : Bool) (p : PilotFiling) : Option Bool := do
  guard (p.born.valid && p.filedOn.valid && p.born.stamp ≤ p.filedOn.stamp)
  if !p.citizen || p.born.year < 2025 || p.born.year > 2028 then return false
  if administrative then
    if p.previous == .processed then return false
    if !(← childIdentifier p) then return false
    householdChild p.born p.filedOn.year (← p.anticipated)
  else
    if p.previous != .noPrior then return false
    householdChild p.born p.filedOn.year (← p.actual)

def pilotDollars (p : PilotFiling) : Option Nat := do
  if !p.made6434Election || !p.ssnIncludedWithElection then return 0
  guard (p.filedOn.valid)
  if p.filedOn.year ≤ 2025 || p.filedOn.year ≥ p.born.year+18 then return 0
  let eligible ← childForPilot true p
  let election : ProtectedLaw.ChildElection :=
    ⟨p.filedOn.year,p.born,eligible,p.previous == .processed,p.ssnIncludedWithElection,
      p.ssnIssued.getD p.filedOn,p.filedOn,false⟩
  return ((ProtectedLaw.pilot election).map (·.childsPaymentProtectedFromListedOffsets)).getD 0

def penaltyForChild (administrative : Bool) (p : PilotFiling) : Option Nat := do
  if !p.made6434Election then return 0
  guard p.filedOn.valid
  if p.filedOn.year < 2026 || childForPilot administrative p == some true then return 0
  let conduct ← p.conduct
  if !conduct.causedByFraud && !negligentElection conduct then return 0
  let eligible ← childForPilot administrative p
  return Preparers.newAccount p.filedOn.year (!eligible) conduct.causedByFraud (negligentElection conduct)

def pilotTerms (p : PilotFiling) : List (Norm Effect) :=
  let literal := childForPilot false p
  let administration := childForPilot true p
  let credit := pilotDollars p
  let tax := penaltyForChild false p
  let comparison := penaltyForChild true p
  let disputed := tax.isSome && comparison.isSome && tax != comparison
  [clause literal.isSome False (.finding "Eligible child under section 6434(c) on actual facts" (literal == some true)),
   clause administration.isSome False
     (.finding "Eligible under proposed section 301.6434-1 on anticipated facts" (administration == some true)),
   clause (p.made6434Election && credit.isSome) False
     (.units "potential pilot dollars after account activation and Treasury confirmation" (credit.getD 0)),
   clause (p.conduct.any negligentElection) False (.finding "Section 6662(c) negligence or disregard" true),
   clause (tax.isNone || comparison.isNone || credit.isNone) False
     (.missing "Issuance and election dates, household and priority facts, or evidence of the cause of the election."),
   clause (tax.isSome && comparison.isSome) disputed (.cents (100*(tax.getD 0))),
   clause disputed False (.units "penalty dollars using section 6434(c)" (tax.getD 0)),
   clause disputed False (.units "penalty dollars if the proposed administrative definition is used" (comparison.getD 0)),
   clause disputed False
     (.conflict "Section 6434(c) and the proposed election definition give different results. Resolve the applicable rule for section 6659 before assessment.")]

def electionFamily : ElectionHousehold :=
  ⟨.childLine .byBirth 0,true,⟨false,false,false,0,false⟩,⟨[],[]⟩,365,0,28000,
    .noJoint,⟨true,80000,.uncontested,none⟩,false⟩

def duplicatePilot : PilotFiling :=
  ⟨true,⟨2026,4,15⟩,⟨2025,1,1⟩,true,.processed,true,true,some ⟨2025,5,1⟩,
    some electionFamily,some electionFamily,some ⟨true,false,.none⟩⟩

def childElectionReview : Rule := rule pilotTerms duplicatePilot

theorem payment_and_child_eligibility :
    let first := {duplicatePilot with previous := .noPrior}
    let sameDay := {first with ssnIssued := some first.filedOn}
    let omitted := {first with ssnIncludedWithElection := false, conduct := some ⟨false,true,.none⟩}
    childForPilot false sameDay = some true ∧ pilotDollars sameDay = some 0 ∧
    childForPilot true omitted = some true ∧ pilotDollars omitted = some 0 ∧
    penaltyForChild true omitted = some 0 ∧ penaltyForChild false omitted = some 0 ∧
    penaltyForChild true {first with ssnIssued := none} = none ∧
    pilotDollars first = some 1000 ∧ penaltyForChild false first = some 0 ∧
    penaltyForChild false duplicatePilot = some 1000 ∧
    householdChild ⟨2026,12,31⟩ 2026 {electionFamily with daysSharingHomeIncludingTemporaryAbsences := 1} = some true ∧
    householdChild ⟨2025,1,1⟩ 2028 {electionFamily with daysSharingHomeIncludingTemporaryAbsences := 183} = some false :=
  by decide +kernel

theorem fault_requires_causal_finding :
    let charge (c : ElectionConduct) := penaltyForChild false {duplicatePilot with conduct := some c}
    charge ⟨false,false,.none⟩ = some 0 ∧ charge ⟨false,true,.none⟩ = some 500 ∧
    charge ⟨false,false,.careless⟩ = some 500 ∧ charge ⟨false,false,.reckless⟩ = some 500 ∧
    charge ⟨true,false,.intentional⟩ = some 1000 ∧
    penaltyForChild false {duplicatePilot with conduct := none} = none ∧
    penaltyForChild true {duplicatePilot with filedOn := ⟨2025,12,31⟩} = some 0 :=
  by decide +kernel

end TaxLaw.ReviewCorporate
