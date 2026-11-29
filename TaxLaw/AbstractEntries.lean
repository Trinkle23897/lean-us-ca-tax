import TaxLaw.MovablesDue
namespace TaxLaw.UnsecuredBooks
open SourceReading Procedure Merchants Lean
def proofOfPayment (destroyedUnder2928 previouslyDelinquent inSummary : Bool) :=
 destroyedUnder2928 && previouslyDelinquent && !inSummary
theorem presumption_needs_destruction (delinquent present : Bool) :
 proofOfPayment false delinquent present = false := rfl
def partPaid (total share allUnits paid : Nat) :=
 allUnits>0 && share>0 && share≤allUnits && paid*allUnits≥total*share
def discharge : Article "CA:2923" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (unsecuredDelinquency,officer,verified,compliesGov) := q
    unsecuredDelinquency && officer && verified && compliesGov)⟩
def unpaidList : Article "CA:2927" :=
  ⟨onFacts (fun items : List (Nat × Nat) => items.filter fun row => row.2>0)⟩
def form : Article "CA:2927.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (allEssential,auditor,supervisors) := q
    allEssential && auditor && supervisors)⟩
def annualList : Article "CA:2927.2" :=
  ⟨onFacts (fun q : Bool × List Nat × List Nat =>
    let (annualDelinquency,unpaid,inserted) := q
    !annualDelinquency || unpaid.all inserted.contains)⟩
def certify : Article "CA:2927.3" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (newListOrAdd,auditorCertifiesTrueEssential) := q
    !newListOrAdd || auditorCertifiesTrueEssential)⟩
def repair : Article "CA:2927.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (otherwiseCorrectableOnOriginal,sameManner,_originalTimeLimit) := q
    otherwiseCorrectableOnOriginal && sameManner)⟩
def proof : Article "CA:2927.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (properRollListOrCertifiedCopy,unpaid,unsecured,rebutted) := q
    properRollListOrCertifiedCopy && unpaid && unsecured && !rebutted)⟩
def partialRelease : Article "CA:2927.7" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat × Nat =>
    let (recordedShareAndRequest,accepted,due,owned,total,paid) := q
    recordedShareAndRequest && accepted && partPaid due owned total paid)⟩
def priorRollRetention : Article "CA:2928" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (supervisorOrder,certifiedList,certifiedMedia,retentionFromOriginalYears) := q
    supervisorOrder && certifiedList && certifiedMedia && retentionFromOriginalYears≥5)⟩
def conclusive : Article "CA:2928.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (disposedBy2928,onceDelinquent,listed) := q
    proofOfPayment disposedBy2928 onceDelinquent listed)⟩
end TaxLaw.UnsecuredBooks
