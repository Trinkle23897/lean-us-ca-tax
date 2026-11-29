import TaxLaw.ReturnConfidentiality
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
def falseStamp : Article "US:7208" := ⟨offense 10000 60⟩
def unauthorizedStamp : Article "US:7209" :=
   ⟨direct (fun q : Bool × Bool => q.1 && !q.2)
      (fun (_coveredStampTransaction,_authorized) => stated 1000 6)⟩
def defiant : Article "US:7210" :=
   ⟨direct (fun q : Bool × Bool => q.1 && q.2)
      (fun (_dulySummoned,_neglectOrNoncompliance) => stated 1000 12 true)⟩
def inflatedPrice : Article "US:7211" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1 && x.2.1>x.2.2)
     (fun (_coveredStatementToSellOrLease,_representedTax,_actual) => stated 1000 12)⟩
def obstruction : Article "US:7212" :=
   ⟨direct (fun q : Bool × Bool => q.1) (fun (_establishedOffenseSubA,lesserPenaltyOnly) =>
     if lesserPenaltyOnly then stated 3000 12 else stated 5000 36)⟩
def publicCorruption : Article "US:7214" :=
   ⟨direct (fun employeeAndSubAOffense : Bool => employeeAndSubAOffense)
      (fun _ => ("Dismissal, judgment for injury and possible informer award",stated 10000 60))⟩
structure Direction where
  seeksParticularAuditOrTerminationByApplicablePerson : Bool
  taxpayerOriginForwarded : Bool
  permitted6103 : Bool
  secretaryPolicyChange : Bool
  willfulRequest : Bool
  employeeReceived : Bool
  recipientFailedToReport : Bool
def impermissible (x : Direction) :=
  x.seeksParticularAuditOrTerminationByApplicablePerson &&
    !(x.taxpayerOriginForwarded || x.permitted6103 || x.secretaryPolicyChange)
def undueInfluence : Article "US:7217" :=
   ⟨direct impermissible (fun q =>
     (q.employeeReceived,q.willfulRequest,q.employeeReceived && q.recipientFailedToReport,stated 5000 60 true))⟩
def internationalCollections : Article "US:7231" :=
   ⟨direct (fun q : Bool × Bool × Bool => q.1 && (!q.2.1 || !q.2.2))
     (fun (_knowingUndertakingSubject7001,_licensed,_compliance) => stated 5000 12)⟩
def registrationFalse : Article "US:7232" :=
   ⟨direct (fun q : Bool × Bool × Bool => q.1 || q.2.1 || q.2.2)
     (fun (_registrationDefault4101,_coveredFalseRepresentation,_willfulFalseStatement) => stated 10000 60 true)⟩
def priceLevy : Article "US:7261" :=
  ⟨direct (fun prohibitedRetailPriceRepresentation : Bool => prohibitedRetailPriceRepresentation)
      (fun _ => 1000)⟩
def taxStillDue : Article "US:7262" :=
   ⟨direct (fun q : Bool × Nat => q.1) (fun (_subject4411DespiteNonpayment,due) => (due,1000,5000))⟩
def taxableGoods : Article "US:7268" :=
   ⟨direct (fun q : Bool × Nat => q.1)
      (fun (_coveredCustodyAndFraudulentPurpose,tax) => ("Flat or alternate minimum",500,2*tax))⟩
def estateMaterials : Article "US:7269" :=
   ⟨direct (fun failureEstateDutyOrProduction : Bool => failureEstateDutyOrProduction)
      (fun _ => (500,"Civil action with costs."))⟩
def insurance : Article "US:7270" :=
   ⟨direct (fun q : Bool × Bool × Nat => q.1 && q.2.1)
      (fun (_4374Failure,_intent,tax) => 2*tax)⟩
def stampDefaults : Article "US:7271" := ⟨onFacts (fun coveredStampOffenses : Nat => 50*coveredStampOffenses)⟩
def unregistered : Article "US:7272" :=
  ⟨direct (fun q : Bool × Bool × Bool => q.1 && !q.2.1)
     (fun (_requiredAndFailed,_excludedUnderSubtitleE,under4101) => if under4101 then 10000 else 50)⟩
def missingStamp (specialTax : Nat) (reasonable deliberate : Bool) :=
   if reasonable then 0 else max 10 specialTax * (if deliberate then 2 else 1)
def displayStamp : Article "US:7273" :=
   ⟨onFacts (fun q : Nat × Bool × Bool => missingStamp q.1 q.2.1 q.2.2)⟩
theorem doubled_floor (tax : Nat) : missingStamp tax false true ≥ 20 := by
    simp [missingStamp]; omega
def ticketDisplay : Article "US:7275" := ⟨onFacts (fun establishedViolationsABC : Nat => 100*establishedViolationsABC)⟩
end TaxLaw.Proceedings
