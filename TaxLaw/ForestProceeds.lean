import TaxLaw.TimberYield
namespace TaxLaw.Utilities
open SourceReading Procedure Merchants Lean
def apportion (total : Nat) (generation : List Nat) :=
 if generation.sum==0 then none else some (generation.map (total*·),generation.sum)
theorem whole_share (t : Nat) (xs : List Nat) :
 (xs.map (t*·)).sum = t*xs.sum := by
 induction xs with
 | nil => simp
 | cons a rest ih => simpa [Nat.mul_add] using congrArg (fun n => t*a+n) ih
def samePeriod (a b : Date) := a.year==b.year && a.quarter==b.quarter
def timberSanction (established : Bool) := if established then some (1000,5000,12) else none
def rulemaking_38701 : Article "CA:38701" :=
  ⟨CivicProperty.institution "Board must enforce the part. It may prescribe rules and limit their retroactive effect."⟩
def appoint_38702 : Article "CA:38702" :=
  ⟨CivicProperty.institution "Appoint necessary administrative staff and representatives for hearings, rules or duties."⟩
def books_38703 : Article "CA:38703" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (owner,compliesRegulatoryRecords) := q
    owner && !compliesRegulatoryRecords)⟩
def examine_38704 : Article "CA:38704" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (boardOrAuthorizedInWriting,ownerOrOperator,verifyOrDetermine) := q
    boardOrAuthorizedInWriting && ownerOrOperator && verifyOrDetermine)⟩
def protected_38705 : Article "CA:38705" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (protectedInformation,disclosed,exception38402or38706,otherPermitted) := q
    protectedInformation && disclosed && !(exception38402or38706 || otherPermitted))⟩
def assessor_38706 : Article "CA:38706" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (timberCountyWrittenRequest,assessorOrDeputyAuthorized,ownCounty,assessorDisclosesProtected,permissibleOtherAssessor408) := q
    (timberCountyWrittenRequest && assessorOrDeputyAuthorized && ownCounty,if assessorDisclosesProtected && !permissibleOtherAssessor408 then 1000 else 0))⟩
def preparer_38707 : Article "CA:38707" :=
  ⟨Stamped.preparer_30455_5.rule⟩
def omitted_38801 : Article "CA:38801" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (requiredReportOrSupplement,failed) := q
    timberSanction (requiredReportOrSupplement && failed))⟩
def fraud_38802 : Article "CA:38802" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (obligor,falseOrFraudulent,intent) := q
    timberSanction (obligor && falseOrFraudulent && intent))⟩
def penalties_38803 : Article "CA:38803" :=
  ⟨onFacts timberSanction⟩
def preclusion_38805 : Article "CA:38805" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (otherRequirements,previouslyDetermined,now) := q
    otherRequirements && samePeriod previouslyDetermined now)⟩
def remit_38901 : Article "CA:38901" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (tax,penalty,interest) := q
    tax+penalty+interest)⟩
def treasury_38903 : Article "CA:38903" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (payment,tax38301) := q
    payment.stamp≥19830801 || !tax38301)⟩
def reimburse_38904 : Article "CA:38904" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (currentApprovedBoardBudget,priorUnspent) := q
    (currentApprovedBoardBudget-2*priorUnspent,currentApprovedBoardBudget,2))⟩
def county_38905_1 : Article "CA:38905.1" :=
  ⟨onFacts (fun q : Nat × Nat × List Nat × Date =>
    let (fyStart,total,generated,received) := q
    if fyStart≥1984 then some (apportion total generated,Stamped.plus 10 received) else none)⟩
def spending_38908 : Article "CA:38908" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (localEntity,receipts38905Or38905_1) := q
    localEntity && receipts38905Or38905_1)⟩
end TaxLaw.Utilities
