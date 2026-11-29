import TaxLaw.DerivativeAssessment
namespace TaxLaw.Disputes
open SourceReading Procedure Merchants Lean
def termination : Article "US:6851" :=
  ⟨direct (fun q : Bool × Date × Option Date => q.1) (fun (_assessed,fullYearDueExtended,filed) =>
      days 60 (extend fullYearDueExtended filed))⟩
def political : Article "US:6852" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_organization501c3PoliticalSpending,_flagrantFinding) =>
      "Immediate income and 4955 tax determinations. Written approval required for assessment.")⟩
def priorToMail : Article "US:6861" :=
  ⟨direct (fun q : Date × Bool => !q.2) (fun (jeopardyAssess,_alreadyMailed6212) => days 60 jeopardyAssess)⟩
def otherUrgent : Article "US:6862" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1 && q.2.2)
    (fun (_jeopardy,_excludedTax,_approval) => "Immediate assessment, notice and demand.")⟩
def coverWithBond : Article "US:6863" :=
  ⟨direct (fun q : Nat × Bool => q.2) (fun (requested,_timelyProperForm) => ("May stay by equal bond.",requested))⟩
def timeWithdrawn : Article "US:6864" :=
  ⟨direct (fun jeopardizedCarrybackPayment : Bool => jeopardizedCarrybackPayment)
    (fun _ => "Section 6164(h).")⟩
def demandCA : Article "CA:19081" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2)
    (fun (_jeopardy,_approval) => "FTB may notify taxpayer or transferees and demand payment now.")⟩
def terminateCA : Article "CA:19082" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && q.2.1 && q.2.2)
    (fun (_current,_jeopardy,_approval) => "May terminate immediately. Notify and demand return and payment.")⟩
def stayCA : Article "CA:19083" :=
  ⟨direct (fun q : Bool × Nat × Nat => !q.1) (fun (_isFinal,wanted,interestThroughPayment) =>
    let total := wanted+interestThroughPayment
    (total,2*total))⟩
def findingCA : Article "CA:19086" :=
  ⟨direct (fun collectionActionAndFinding19081 : Bool => collectionActionAndFinding19081)
    (fun _ => "Presumptive evidence of jeopardy.")⟩
structure Custody where
  definedCashInPhysicalCustody : Nat
  claimedAsOwn : Bool
  claimedAsOtherIdentifiableOwnerAcknowledges : Bool
def prima (q : Custody) :=
  q.definedCashInPhysicalCustody>10000 && !q.claimedAsOwn && !q.claimedAsOtherIdentifiableOwnerAcknowledges
def presumption (reference : String) :=
  direct prima (fun q => (q.definedCashInPhysicalCustody,reference,
    "Presume single individual's income and jeopardy. Possessor treated as taxpayer as specified. Check substituted owner."))
def moneyUS : Article "US:6867" := ⟨presumption "highest §1"⟩
def moneyCA : Article "CA:19093" := ⟨presumption "maximum §17041"⟩
theorem not_just_possession (x : Custody) (own : x.claimedAsOwn) : prima x = false := by simp [prima,own]
end TaxLaw.Disputes
