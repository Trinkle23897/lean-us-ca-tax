import TaxLaw.PrimaryPayment
namespace TaxLaw.Checkoff
open SourceReading Procedure Merchants Lean
inductive Party where
 | major | minor | newParty
 deriving DecidableEq
def categorize (priorVotes all : Nat) : Party :=
 if 4*priorVotes≥all then .major else if 20*priorVotes≥all then .minor else .newParty
structure Campaign where
  priorTotal : Nat
  priorPartyVotes : Nat
  allVotesOfReturningCandidate : Nat
  eligibleExtraPriorRule : Bool
  priorMajorSum : Nat
  priorMajors : Nat
  currentVotes : Nat
  currentTotal : Nat
  currentMajorSum : Nat
  currentMajors : Nat
  applicableFullPayment : Nat
  qualifiedCosts : Nat
  relevantOutsideContributions : Nat
  evidenceAndRecordsPromised : Bool
  agreedToAuditAndRepayment : Bool
  writtenExpenseAndContributionCertificationsOfAppropriateClass : Bool
def ok (x : Campaign) :=
  x.evidenceAndRecordsPromised && x.agreedToAuditAndRepayment &&
   x.writtenExpenseAndContributionCertificationsOfAppropriateClass
def cap (x : Campaign) :=
  min x.applicableFullPayment x.qualifiedCosts - x.relevantOutsideContributions
def priorWeight (x : Campaign) :=
  let bonus := x.allVotesOfReturningCandidate
  let base := if categorize x.priorPartyVotes x.priorTotal == .minor then x.priorPartyVotes else 0
  if x.eligibleExtraPriorRule && categorize bonus x.priorTotal == .minor then max base bonus else base
def weight (x : Campaign) :=
 let a := priorWeight x * x.priorMajors * x.currentMajorSum
 let b := if 20*x.currentVotes≥x.currentTotal then x.currentVotes*x.currentMajors*x.priorMajorSum else 0
 max a b
def denominator (x : Campaign) := x.priorMajorSum*x.currentMajorSum
def minorPaid (x : Campaign) :=
  min (weight x*x.applicableFullPayment) (cap x * denominator x)
def statutoryAmount (x : Campaign) :=
 if categorize x.priorPartyVotes x.priorTotal == .major then (x.applicableFullPayment,1)
 else (minorPaid x,denominator x)
theorem outside_covers_cost (x : Campaign) (p : x.qualifiedCosts ≤ x.relevantOutsideContributions) :
    minorPaid x=0 := by
 have z : cap x=0 := by unfold cap; omega
 simp [minorPaid,z]
def conventions (d : Date) := d.stamp < (⟨2014,4,3⟩ : Date).stamp
theorem sunset_2025 (d : Date) (h : d.year=2025) : ¬ conventions d := by
  simp [conventions,California.Date.stamp,h]
  omega
def electionFundAct : Article "US:9001" :=
  ⟨shortName "Presidential Election Campaign Fund Act"⟩
def classify : Article "US:9002" :=
  ⟨direct (fun q : Nat × Nat => q.1≤q.2 && q.2>0) (fun (votes,all) => categorize votes all)⟩
def qualifications : Article "US:9003" :=
  ⟨onFacts ok⟩
def contributionAmount : Article "US:9004" :=
  ⟨direct (fun q : Campaign => ok q && denominator q>0 && q.priorTotal>0 && q.currentTotal>0 &&
       q.priorPartyVotes≤q.priorTotal && q.allVotesOfReturningCandidate≤q.priorTotal && q.currentVotes≤q.currentTotal) statutoryAmount⟩
def certifyNow : Article "US:9005" :=
  ⟨tenDays⟩
def fundTransfer : Article "US:9006" :=
  ⟨onFacts (fun q : List Nat × Nat =>
    let (valid6096DesignationsSincePreviousElection,proposedTotal) := q
    decide (proposedTotal ≤ valid6096DesignationsSincePreviousElection.sum))⟩
def generalAudit : Article "US:9007" :=
  ⟨excessRule⟩
def conventionsEnd : Article "US:9008" :=
  ⟨direct (fun d : Date => d.valid && !decide (d.stamp < 20140403))
   (fun _ => "Entitlement terminated. Transfer convention accounts to 10-Year Pediatric Research Initiative Fund.")⟩
def report : Article "US:9009" :=
  ⟨shortName "Report to Senate and House as soon as practicable after election."⟩
def generalRecovery : Article "US:9010" :=
  ⟨recovery⟩
def review : Article "US:9011" :=
  ⟨review30⟩
def overspending : Article "US:9012" :=
  ⟨direct (fun q : Bool × Nat × Nat => q.1 && q.2.2<q.2.1)
    (fun (_knowingAndWillfulCandidateOrCommittee,_qualifiedExpense,_majorEntitlement) => Proceedings.stated 5000 12)⟩
end TaxLaw.Checkoff
