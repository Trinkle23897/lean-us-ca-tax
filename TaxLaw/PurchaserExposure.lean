import TaxLaw.ResoldProceeds
namespace TaxLaw.ExciseSecurity
open SourceReading Procedure Merchants Lean
def maxAnswer (s : Succession) : Option Date := do
 let q ← s.requestReceived
 let longStop := California.Statute.plusDays 90 (later s.bought (some q))
 return earlier longStop (s.recordsAvailable.map (fun r => California.Statute.plusDays 60 (later q (some r))))
def successor (short : Bool) (s : Succession) : Clearance :=
 let deadline := if short then maxAnswer s else answerBy s
 let done := s.clearanceIssuedOrBoardPaidReceiptProduced.any (fun d => d.stamp ≤ s.releaseOn.stamp) ||
   deadline.any (fun last => last.stamp < s.releaseOn.stamp &&
      !s.agencyMailedRequiredSumToRecordAddress.any (fun d => d.stamp ≤ last.stamp))
 let cap := if s.contractBusinessOrStockForValue && !done then
   min s.includedDebtThroughPaymentCents s.moneyPropertyAndAssumedLiabilitiesCents else 0
 ⟨deadline, cap, if s.actuallyFailedToRetainRequiredSum then cap else 0, enforceUntil s⟩
theorem diesel_matches_sales (s : Succession) :
 successor false s = buyerRisk s := by rfl
theorem capped_at_price (short : Bool) (s : Succession) :
 (successor short s).personalExposureOnThisFailureCents ≤ s.moneyPropertyAndAssumedLiabilitiesCents := by
 unfold successor; dsimp; grind
theorem bound_even_without_records (q : Date) (s : Succession)
 (h : s.requestReceived = some q) (m : s.recordsAvailable = none) :
 maxAnswer s = some (California.Statute.plusDays 90 (later s.bought (some q))) := by
 simp [maxAnswer,h,m,earlier]
structure Acquirer where
 railroadOrTimberBusiness : Bool
 purchase : Succession
 deriving ToJson,FromJson,Repr
def compareRisk (x : Acquirer) : Except String Clearance := do
 let _ ← clearance x.purchase
 return successor x.railroadOrTimberBusiness x.purchase
def takeoverDay (timber : Bool) (day : Nat) : Acquirer :=
 let s := takeover day false false
 ⟨timber,{s with requestReceived := some ⟨2025,1,15⟩}⟩
def officerRisk (closed responsibleWhenDue intentional conscious voluntary : Bool) (unpaid : Amounts) :=
 if closed && responsibleWhenDue && intentional && conscious && voluntary then full unpaid else 0
def missedNoticeRisk (acquirer complied : Bool) (upToDate : Amounts) (fairValue : Nat) :=
 if acquirer && !complied then min (upToDate.tax+upToDate.penalty) fairValue else 0
theorem no_interest_on_transfer (a c : Bool) (debt : Amounts) (v i : Nat) :
 missedNoticeRisk a c {debt with interest := i} v = missedNoticeRisk a c debt v := by rfl
def retain_11521 : Article "CA:11521" :=
  ⟨onFacts (fun q : Bool × Succession =>
    let (businessTransferred,x) := q
    if businessTransferred then (successor true x).furtherWithholdingCents else 0)⟩
def retain_38561 : Article "CA:38561" :=
  ⟨retain_11521.rule⟩
def retain_46451 : Article "CA:46451" :=
  ⟨onFacts (fun q : Bool × Succession =>
    let (businessTransferred,x) := q
    if businessTransferred || x.contractBusinessOrStockForValue then (successor false x).furtherWithholdingCents else 0)⟩
def retain_60471 : Article "CA:60471" :=
  ⟨retain_46451.rule⟩
def retain_9021 : Article "CA:9021" :=
  ⟨retain_46451.rule⟩
def buyer_46452 : Article "CA:46452" :=
  ⟨onFacts (successor false)⟩
def buyer_60472 : Article "CA:60472" :=
  ⟨buyer_46452.rule⟩
def buyer_9022 : Article "CA:9022" :=
  ⟨buyer_46452.rule⟩
def buyer_11522 : Article "CA:11522" :=
  ⟨onFacts (successor true)⟩
def buyer_38562 : Article "CA:38562" :=
  ⟨buyer_11522.rule⟩
def enforce_11524 : Article "CA:11524" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (successorObligated,purchaseNotified,servedOn) := q
    (successorObligated && withinMonths purchaseNotified 36 servedOn,"Reconsideration allowed. No additional penalty for overdue payment."))⟩
def enforce_38564 : Article "CA:38564" :=
  ⟨enforce_11524.rule⟩
def enforce_46454 : Article "CA:46454" :=
  ⟨enforce_11524.rule⟩
def enforce_60474 : Article "CA:60474" :=
  ⟨enforce_11524.rule⟩
def enforce_9024 : Article "CA:9024" :=
  ⟨enforce_11524.rule⟩
def willful_11533 : Article "CA:11533" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Amounts =>
    let (closed,duty,intentional,conscious,voluntary,a) := q
    officerRisk closed duty intentional conscious voluntary a)⟩
def willful_38574 : Article "CA:38574" :=
  ⟨willful_11533.rule⟩
def samePeriod_55191 : Article "CA:55191" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (liable6071_1,liable6814,coveredForPeriod,part21_1,owed) := q
    if (liable6071_1 || liable6814) && coveredForPeriod && !part21_1 then owed else 0)⟩
def clearance_38563 : Article "CA:38563" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (paid,secured) := q
    (paid || secured,"Security outside section 38501 limits"))⟩
def notify_7956 : Article "CA:7956" :=
  ⟨onFacts (fun q : Date × Option Date =>
    let (ceases,sentWritten) := q
    sentWritten.any (fun d : Date => d.stamp ≤ ceases.stamp))⟩
def identify_7957 : Article "CA:7957" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (statedDate,saleOrTransfer,purchaserNameAndAddress) := q
    statedDate && (!saleOrTransfer || purchaserNameAndAddress))⟩
def accelerate_7958 : Article "CA:7958" :=
  ⟨onFacts (fun q : Date × Nat × Nat =>
    let (exitDate,already,future) := q
    (exitDate,already+future,"Report, pay and surrender license forthwith"))⟩
def motorBuyer_7959 : Article "CA:7959" :=
  ⟨onFacts (fun q : Bool × Bool × Amounts × Nat =>
    let (acquired,notified,a,value) := q
    missedNoticeRisk acquired notified a value)⟩
end TaxLaw.ExciseSecurity
