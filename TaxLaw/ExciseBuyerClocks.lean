import TaxLaw.SuccessorSale
namespace TaxLaw.StateProcedureLaw
open Merchants
open California (Date)

-- RTC 60472(b)(2) lists only the certificate request and record access.
def dieselAnswerBy (s : Succession) : Option Date := do
  let requested ← s.requestReceived
  let available ← s.recordsAvailable
  return California.Statute.plusDays 60 (Procedure.later requested (some available))
def clearanceAt (deadline : Option Date) (s : Succession) : Clearance :=
  let done := s.clearanceIssuedOrBoardPaidReceiptProduced.any (fun d => d.stamp ≤ s.releaseOn.stamp) ||
    deadline.any (fun last => last.stamp < s.releaseOn.stamp &&
      !s.agencyMailedRequiredSumToRecordAddress.any (fun d => d.stamp ≤ last.stamp))
  let cap := if s.contractBusinessOrStockForValue && !done then
    min s.includedDebtThroughPaymentCents s.moneyPropertyAndAssumedLiabilitiesCents else 0
  ⟨deadline,cap,if s.actuallyFailedToRetainRequiredSum then cap else 0,enforceUntil s⟩
def dieselBuyerRisk (s : Succession) := clearanceAt (dieselAnswerBy s) s
def laterDieselSale : Succession :=
  {takeover 5 true false with bought := ⟨2025,3,1⟩, purchaseReported := some ⟨2025,3,3⟩}
theorem diesel_does_not_restart_at_later_sale :
    (dieselBuyerRisk laterDieselSale).answerThrough = some ⟨2025,4,4⟩ ∧
    (dieselBuyerRisk laterDieselSale).personalExposureOnThisFailureCents = 0 ∧
    (buyerRisk laterDieselSale).answerThrough = some ⟨2025,4,30⟩ ∧
    (buyerRisk laterDieselSale).personalExposureOnThisFailureCents = 4000000 := by decide +kernel
end TaxLaw.StateProcedureLaw
