import TaxLaw.AppealStay
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
inductive Removal where
  | inefficiency | neglect | malfeasance | other
  deriving DecidableEq
structure TermFacts where
  enteredYear : Nat
  appointedByPresidentWithSenateOnFitness : Bool
  cause : Removal
  noticeAndPublicHearingOpportunity : Bool
def presidentRemoval (x : TermFacts) := x.noticeAndPublicHearingOpportunity && x.cause != .other
theorem other_excluded (x : TermFacts) (h : x.cause = .other) : presidentRemoval x = false := by
  simp [presidentRemoval,h]
structure JudgeAge where
  yearsOld : Nat
  serviceYears : Nat
  permanentlyDisabled : Bool
  termCompletedWithoutReappointment : Bool
  writtenWillingnessWithinSixToNineMonths : Bool
def tableEligible (x : JudgeAge) : Bool :=
  65 ≤ x.yearsOld && 10 ≤ x.serviceYears && 80 ≤ x.yearsOld + x.serviceYears
theorem table_equiv (x : JudgeAge) : tableEligible x = true ↔
    65 ≤ x.yearsOld ∧ max 10 (80-x.yearsOld) ≤ x.serviceYears := by
  simp only [tableEligible,Bool.and_eq_true,decide_eq_true_eq]
  omega
def regularRetire (x : JudgeAge) :=
   (x.yearsOld ≥ 70 || x.permanentlyDisabled,
    tableEligible x || (x.serviceYears ≥ 15 && x.termCompletedWithoutReappointment &&
       x.writtenWillingnessWithinSixToNineMonths))
def specialRetire (x : JudgeAge) := (x.permanentlyDisabled,tableEligible x)

def constitutionalCourt : Article "US:7441" :=
  ⟨onFacts (fun _ : Unit => ("US Tax Court", "Article I court of record", "Chief judge and judges. Independent of executive."))⟩
def grantJurisdiction : Article "US:7442" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (title26,irc1939ChOneToFour,revenue1926TitlesTwoThree,laterThan19260226) := q
    title26 || irc1939ChOneToFour || revenue1926TitlesTwoThree || laterThan19260226)⟩
def regularTerm : Article "US:7443" :=
  ⟨direct (fun x : TermFacts => x.appointedByPresidentWithSenateOnFitness)
   (fun x => (19,x.enteredYear+15,presidentRemoval x))⟩
def specialAssignment : Article "US:7443A" :=
  ⟨direct (fun coveredSubB : Nat => coveredSubB ≥ 1 && coveredSubB ≤ 7)
    (fun paragraph => ("Chief judge may assign",decide (paragraph ≤ 6)))⟩
def quorum : Article "US:7444" :=
  ⟨direct (fun q : Nat × Nat => q.1>0 && q.2 ≤ q.1)
    (fun (membership,attending) => decide (attending*2>membership))⟩
def sitAt : Article "US:7445" :=
  ⟨onFacts (fun placeWithinUS : Bool => ("Principal office DC",placeWithinUS))⟩
def session : Article "US:7446" :=
  ⟨onFacts (fun _ : Unit => "Chief judge schedules reasonable opportunity with least practicable inconvenience and expense.")⟩
def retirement : Article "US:7447" :=
  ⟨onFacts regularRetire⟩
def specialAge : Article "US:7447A" :=
  ⟨onFacts specialRetire⟩
def survivorsWithholding : Article "US:7448" :=
  ⟨direct (fun x : Bool × Nat => x.1) (fun (_validElection,salary) => (salary*35,1000))⟩
def judgeComplaint : Article "US:7466" :=
  ⟨direct (fun judicialConductComplaint : Bool => judicialConductComplaint)
    (fun _ => "Use rules consistent with 28 USC chapter 16. Removals under 7443(f) go through Judicial Conference to President.")⟩
end TaxLaw.Proceedings
