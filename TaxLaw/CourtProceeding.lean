import TaxLaw.FederalTaxJudges
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
def tollDays (periodLength : Nat) (coveredDueDay : Bool) : Nat :=
  if coveredDueDay then periodLength+14 else 0
theorem unavailable_days (n : Nat) :
  tollDays n true ≥ 14 ∧ tollDays n false = 0 := by simp [tollDays]
inductive CourtFee where
  | conference | practice | other
def allocation : CourtFee → String
 | .conference => "Conference expenses"
 | .practice => "Independent disciplinary counsel and pro se services"
 | .other => "Special Treasury fund to offset appropriation for operation and maintenance"
def closedOnDueDate : Article "US:7451" :=
  ⟨direct (fun x : Date × Nat × Bool => x.1.valid2025 && (!x.2.2 || x.2.1 > 0))
    (fun (due,periodLength,eitherFilingLocationInaccessibleOnDueDate) =>
      (60,days (tollDays periodLength eitherFilingLocationInaccessibleOnDueDate) due))⟩
def courtRep : Article "US:7452" :=
  ⟨onFacts (fun _ : Unit => "IRS Chief Counsel or delegate represents Secretary.")⟩
def evidenceRules : Article "US:7453" :=
  ⟨onFacts (fun actually7436cOr7463 : Bool =>
    ("Court practice and procedure",if actually7436cOr7463 then "Court evidence rules" else "Federal Rules of Evidence"))⟩
def fraudProof : Article "US:7454" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
   (fun (_intentionalFraudIssue,_specifiedKnowledgeIssueSubB) => "Burden on Secretary.")⟩
def service : Article "US:7455" :=
  ⟨direct (fun q : Bool × Bool => q.1 || q.2)
      (fun (_certified,_registered) => "Mailing is sufficient service of covered court paper.")⟩
def witnessOrder : Article "US:7456" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (judgeIncludingSpecial,clerkDeputyOrEmployeeWithWrittenDesignation,subpoenaOrdered) := q
    (judgeIncludingSpecial || clerkDeputyOrEmployeeWithWrittenDesignation,judgeIncludingSpecial && subpoenaOrdered))⟩
def witnessCost : Article "US:7457" :=
  ⟨onFacts (fun forSecretary : Bool =>
     ("US court witness fees, mileage and deposition costs",if forSecretary then "Secretary, advance permitted" else "Requesting party, subject to court rules"))⟩
def hearingNotice : Article "US:7458" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (divisionOpportunityGiven,chiefSpecificallyOrders) := q
    ("Open hearings with recorded testimony",!divisionOpportunityGiven || chiefSpecificallyOrders))⟩
def dismissalOrder : Article "US:7459" :=
  ⟨direct (fun x : Bool × Bool × Option Nat => x.1 && !x.2.1)
    (fun (_deficiencyPetitionDismissed,_jurisdictionLacking,ascertainableAmount) => ascertainableAmount)⟩
def divisionReport : Article "US:7460" :=
  ⟨direct (fun x : Date × Bool => !x.2)
    (fun (day,_reviewDirectedInPeriod) => ("Court report within",days 30 day))⟩
def publicCourtRecord : Article "US:7461" :=
  ⟨onFacts (fun x : Bool × Bool × Bool =>
    let (protectedByCourt,finalDecision,partyMotionForEntitledOriginal) := x
    (!protectedByCourt,finalDecision && partyMotionForEntitledOriginal))⟩
def publishedProof : Article "US:7462" :=
  ⟨direct (fun authorizedPublication : Bool => authorizedPublication)
    (fun _ => "Competent federal and state court evidence without further authentication.")⟩
def trustee : Article "US:7464" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_title11Trustee,_debtorParty) => "May intervene for debtor estate.")⟩
def transfereeLinks : Article "US:7465" :=
  ⟨Remedy.references ["6902(a)","6902(b)"]⟩
def administrativeAuthority : Article "US:7470" :=
  ⟨onFacts (fun q : Bool × Bool =>
     let (availableUnderManagementLawOfUSCourt,inconsistentHere) := q
     availableUnderManagementLawOfUSCourt && !inconsistentHere)⟩
def conferenceCharge : Article "US:7470A" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1 && q.2.2)
    (fun (_participant,_judgeOrSpecial,_reasonable) => allocation .conference)⟩
def courtClerk : Article "US:7471" :=
  ⟨onFacts (fun _ : Unit => "Court may appoint clerk outside competitive service rules, serving at pleasure.")⟩
def spending : Article "US:7472" :=
  ⟨direct (fun functionallyNecessary : Bool => functionallyNecessary)
     (fun _ => "Authorized with applicable voucher and appropriation rules.")⟩
def feeDestination : Article "US:7473" :=
  ⟨onFacts allocation⟩
def recordCharge : Article "US:7474" :=
  ⟨onFacts (fun x : Nat × Nat =>
    let (requestedTranscriptOrCopy,districtClerkLawFee) := x
    decide (requestedTranscriptOrCopy ≤ districtClerkLawFee))⟩
def practiceCharge : Article "US:7475" :=
  ⟨direct (fun q : Bool × Nat => q.1 && q.2 ≤ 30)
     (fun (_practitioner,_annualDollars) => allocation .practice)⟩
end TaxLaw.Proceedings
