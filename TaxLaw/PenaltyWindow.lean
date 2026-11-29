import TaxLaw.ProvenRemittance
namespace TaxLaw.BillPayment
open SourceReading Procedure Merchants Lean
structure SecuredBill where
 fullRealCents : Nat
 fullPersonalCents : Nat
 oddToSecond : Bool
 localResolutionSplitsPersonal : Bool
 second : Bool
 firstPaid : Bool
 sentOn : Date
 remittance : Remit
 closureDays : List Date
 localClosing : Nat
 actualAndAdoptedCostCents : Nat
 collectorAddressFailureProved : Bool
 timelyAcquisitionAndCountyCancellationApproved : Bool
 entireInstallmentOnlyNoOtherCause : Bool
 deriving Repr,ToJson,FromJson
def splitBill (b : SecuredBill) :=
 California.Property.installments b.fullRealCents b.fullPersonalCents b.oddToSecond
  b.localResolutionSplitsPersonal
def paidDate : Secured.Received → Option Date
 | .deemedDate2512 d => some d
 | .acceptedAt m => some m.day
 | .notByDeadline => none
def cancellation (q : SecuredBill) (paid : Option Date) :=
 q.collectorAddressFailureProved || q.timelyAcquisitionAndCountyCancellationApproved ||
 paid.any (fun day => day.stamp≤(California.Statute.plusDays 30 q.sentOn).stamp)
theorem overflow_cent (b : SecuredBill) :
 (splitBill b).1+(splitBill b).2=b.fullRealCents+b.fullPersonalCents :=
 California.Property.installments_preserve _ _ _ _
structure Penalty where
 creditedOn : Option Date
 delinquencyDay : Date
 canceledValue : Nat
 balanceUnpaidPrincipal : Nat
 chargeCents : Nat
 recordCostBeforeSeparateReliefCents : Nat
 installmentCents : Nat
 deriving Repr,ToJson,DecidableEq
def installment (q : SecuredBill) : Except String Penalty := do
 if !q.entireInstallmentOnlyNoOtherCause || (q.second && !q.firstPaid) ||
  !q.sentOn.valid || q.sentOn.stamp < 20250701 || q.remittance.redemptionUnder3707 ||
  q.remittance.actualReceiptOrAcceptance.day.stamp > 20260630 then
   throw "只处理 2025–26 财年同一项目、全期付款及第一期已付后的第二期"
 let (first,second) := splitBill q
 let due := if q.second then second else first
 let some point := Secured.adjusted q.second q.closureDays | throw "核对关闭期间"
 let some next := Returns.following (California.Statute.plusDays 1 point) q.closureDays
                 | throw "核对下一个营业日"
 let r ← creditDate q.remittance point next
 let received := paidDate r
 if (received.getD q.remittance.actualReceiptOrAcceptance.day).stamp < q.sentOn.stamp then
   throw "先付款或后寄账单的事项另审"
 let raw ← Secured.item ⟨q.closureDays,q.localClosing,r,0⟩ q.second due q.actualAndAdoptedCostCents
 let waived := if cancellation q received then raw.penaltyCents else 0
 return ⟨received,point,waived,if received.isNone then due else 0,raw.penaltyCents-waived,raw.recordCostCents,due⟩
def mailedBill (second postal : Bool) : SecuredBill :=
 ⟨2000001,60000,false,false,second,true,⟨2025,10,28⟩,sampleRemit second postal,
  [],1020,8300,false,false,true⟩
def revised : SecuredBill :=
 {mailedBill true false with sentOn:=⟨2026,3,14⟩}
def canPaySeparate (second firstPaid defaulted : Bool) := !defaulted && (!second || firstPaid)
def november : Article "CA:2605" :=
  ⟨direct (fun x : SecuredBill => !x.localResolutionSplitsPersonal) (fun x => (Secured.dueDate false,(splitBill x).1))⟩
def february : Article "CA:2606" :=
  ⟨direct (fun x : SecuredBill => !x.localResolutionSplitsPersonal) (fun x => (Secured.dueDate true,(splitBill x).2))⟩
def prior : Article "CA:2607" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (second,firstPaid,defaulted,_priorDelinquent) := q
    canPaySeparate second firstPaid defaulted)⟩
def discount : Article "CA:2607.1" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (authorized,day,annualDiscountedCents) := q
    if authorized && day.stamp ≤ (Secured.dueDate false).stamp then some annualDiscountedCents else none)⟩
def earlierReceipt : Article "CA:2608" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (fixedByCollector,proposed,due) := q
    fixedByCollector && proposed.stamp<due.stamp)⟩
def minimumPeriod : Article "CA:2610.5" :=
  ⟨onFacts (fun q : SecuredBill × Option Date =>
    let (bill,paid) := q
    cancellation bill paid)⟩
def splitElection : Article "CA:2700" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (countyAdopts,priorToAuditorDue,laterReversed) := q
    countyAdopts && priorToAuditorDue && !laterReversed)⟩
def otherLiens : Article "CA:2700.1" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool =>
    let (lienOnLand,collectedWithCountyOrSecured,cents,secondOdd) := q
    if lienOnLand && collectedWithCountyOrSecured then some (California.Property.installments cents 0 secondOdd true) else none)⟩
def bothNovember : Article "CA:2701" :=
  ⟨direct SecuredBill.localResolutionSplitsPersonal (fun x => (Secured.dueDate false,(splitBill x).1))⟩
def bothFebruary : Article "CA:2702" :=
  ⟨direct SecuredBill.localResolutionSplitsPersonal (fun x => (Secured.dueDate true,(splitBill x).2))⟩
def sequential : Article "CA:2703" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (second,firstPaid,defaulted,_prior) := q
    canPaySeparate second firstPaid defaulted)⟩
def earlyPenalty : Article "CA:2704" :=
  ⟨direct (fun x : SecuredBill => x.localResolutionSplitsPersonal && !x.second) installment⟩
def finalPenalty : Article "CA:2705" :=
  ⟨direct (fun x : SecuredBill => x.localResolutionSplitsPersonal && x.second) installment⟩
def adjust : Article "CA:2705.5" :=
  ⟨onFacts (fun q : Bool × List Date × Nat =>
    let (second,closures,close) := q
    (Secured.adjusted second closures,Secured.closing close))⟩
def cost : Article "CA:2706" :=
  ⟨onFacts (fun q : Bool × List Nat =>
    let (delinquentSecond,actualOrAdoptedPerValuation) := q
    if delinquentSecond then (actualOrAdoptedPerValuation.map (min 5500)).sum else 0)⟩
def delinquentRoll : Article "CA:2707" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (afterSecond,alphaOrNumeric,allAffected) := q
    !afterSecond || (alphaOrNumeric && allAffected))⟩
end TaxLaw.BillPayment
