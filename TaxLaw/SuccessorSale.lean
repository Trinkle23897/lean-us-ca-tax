import TaxLaw.PrepaidCredit
namespace TaxLaw.Merchants
open SourceReading Procedure Lean
-- Assess the duty as of the date on which funds would be released.
-- A later discharge of *further* withholding does not erase a prior failure.
structure Succession where
  contractBusinessOrStockForValue : Bool
  moneyPropertyAndAssumedLiabilitiesCents : Nat
  includedDebtThroughPaymentCents : Nat
  bought : Date
  purchaseReported : Option Date
  requestReceived : Option Date
  recordsAvailable : Option Date
  clearanceIssuedOrBoardPaidReceiptProduced : Option Date
  agencyMailedRequiredSumToRecordAddress : Option Date
  releaseOn : Date
  actuallyFailedToRetainRequiredSum : Bool
  deriving ToJson, FromJson, Repr
def answerBy (s : Succession) : Option Date := do
  let r ← s.requestReceived
  let d ← s.recordsAvailable
  return California.Statute.plusDays 60 (later (later s.bought (some r)) (some d))
def discharged (s : Succession) :=
  s.clearanceIssuedOrBoardPaidReceiptProduced.any (fun d => d.stamp ≤ s.releaseOn.stamp) ||
    (answerBy s).any (fun last => last.stamp < s.releaseOn.stamp &&
      !s.agencyMailedRequiredSumToRecordAddress.any (fun d => d.stamp ≤ last.stamp))
def money (s : Succession) :=
  if s.contractBusinessOrStockForValue && !discharged s then
    min s.includedDebtThroughPaymentCents s.moneyPropertyAndAssumedLiabilitiesCents else 0
def holdAmount : Article "CA:6811" := ⟨onFacts money⟩
def enforceUntil (s : Succession) := s.purchaseReported.map (months · 36)
structure Clearance where
  answerThrough : Option Date
  furtherWithholdingCents : Nat
  personalExposureOnThisFailureCents : Nat
  enforceThrough : Option Date
  deriving ToJson, Repr, DecidableEq
def buyerRisk (s : Succession) : Clearance :=
  ⟨answerBy s,money s,if s.actuallyFailedToRetainRequiredSum then money s else 0,enforceUntil s⟩
def purchaserLiability : Article "CA:6812" := ⟨onFacts buyerRisk⟩
def issueAfter : Article "CA:6813" :=
  ⟨direct (fun allPaidOrSatisfactorilySecured : Bool × Bool =>
    allPaidOrSatisfactorilySecured.1 || allPaidOrSatisfactorilySecured.2)
    (fun _ => "May issue according to records as of certificate. §6701 limits do not apply to this security.")⟩
structure SuccessorNotice where
  obligation : Bool
  reported : Date
  notice : Service
  cause : Cause
def enforceBuyer : Article "CA:6814" :=
  ⟨direct (fun q : SuccessorNotice => q.obligation &&
    (served q.notice).any (fun d => d.stamp ≤ (months q.reported 36).stamp))
    (fun q => ("Art. 5 reconsideration and finality. Penalty relief discretionary.",
      excused q.cause,filingOutstanding q.cause))⟩
def finalSecurity : Article "CA:6815" :=
  ⟨direct (fun qualifying6701HeldAtShutdown_applied_shutdownDay : Bool × Nat × Date =>
     qualifying6701HeldAtShutdown_applied_shutdownDay.1)
     (fun q => (q.2.2,q.2.1,"Cash, government bonds, or insured bank or savings deposits treated paid at shutdown."))⟩
def clearance (x : Succession) : Except String Clearance := do
  if !x.releaseOn.valid2025 || !x.bought.valid || x.bought.stamp > x.releaseOn.stamp ||
    [x.purchaseReported,x.requestReceived,x.recordsAvailable,x.clearanceIssuedOrBoardPaidReceiptProduced,
      x.agencyMailedRequiredSumToRecordAddress].any (fun o => o.any fun d => !d.valid || d.stamp > x.releaseOn.stamp)
    then throw "Review effective dates through this release, holidays and any earlier default separately."
  return buyerRisk x
def takeover (releaseDay : Nat) (ready mailed : Bool) : Succession :=
  ⟨true,4000000,6200000,⟨2025,1,3⟩,some ⟨2025,1,10⟩,some ⟨2025,1,6⟩,
    if ready then some ⟨2025,2,3⟩ else none, none, if mailed then some ⟨2025,4,4⟩ else none,
    ⟨2025,4,releaseDay⟩,true⟩
theorem limited_to_value (x : Succession) :
    (buyerRisk x).personalExposureOnThisFailureCents ≤ x.moneyPropertyAndAssumedLiabilitiesCents ∧
    (x.recordsAvailable = none → answerBy x = none) := by
  constructor
  · simp only [buyerRisk,money]; split <;> grind
  · intro h
    unfold answerBy; cases x.requestReceived <;> simp [h]
end TaxLaw.Merchants
