import TaxLaw.CarrierEnforce
namespace TaxLaw.Insurers
open Lean SourceReading
open California (Date)

def publicationDays (amountCents : Nat) := if 5000000 < amountCents then 10 else 0
def cancelExcess : Article "CA:12951" :=
  ⟨direct (fun excessIllegallyAssessed : Nat => excessIllegallyAssessed > 0)
    (fun x => (x,publicationDays x,"record payer; certify, authorize cancellation on both records, and mail notice"))⟩
def believedIllegal : Article "CA:12952" :=
  ⟨direct (fun commissionerDiscoversSuspectAssessment : Bool => commissionerDiscoversSuspectAssessment)
     (fun _ => "notify board in writing with information on correctness")⟩

structure Demand where
  taxYear : Nat
  marine : Bool
  assessmentFinal : Option Date
  overpaid : Date
  writtenSpecificClaimFiledWithEither : Option Date
  approved : Option Date
  duplicateOrErroneousOrIllegalFoundAndCertified : Bool
  collectedCents : Nat
  lawfulCents : Nat
  dueAndPayableHereCents : Nat
  deriving Repr, ToJson, FromJson
def timeBar (p : Demand) :=
  let standard := Procedure.months (origin p.taxYear p.marine) 48
  let payment := Procedure.months p.overpaid 6
  Procedure.later (Procedure.later standard payment)
    (p.assessmentFinal.map fun d => Procedure.months d 6)
def preserved (p : Demand) :=
  p.writtenSpecificClaimFiledWithEither.any (fun d => d.stamp ≤ (timeBar p).stamp)
def agencyAllowed (x : Demand) :=
  x.duplicateOrErroneousOrIllegalFoundAndCertified &&
    x.approved.any (fun d => preserved x || d.stamp ≤ (timeBar x).stamp)

structure Proceeds where
  limitationDate : Date
  timelyClaim : Bool
  creditOrRefundAuthorized : Bool
  creditCents : Nat
  refundCents : Nat
  minimumPublicRecordDays : Nat
  deriving Repr, DecidableEq, ToJson

def proceeds (p : Demand) : Proceeds :=
  let valid := agencyAllowed p
  let excess := if valid then p.collectedCents-p.lawfulCents else 0
  ⟨timeBar p,preserved p,valid,min excess p.dueAndPayableHereCents,
    excess-p.dueAndPayableHereCents,publicationDays excess⟩
def certifiedReturn : Article "CA:12977" := ⟨direct agencyAllowed proceeds⟩
def refundLimit : Article "CA:12978" := ⟨direct (fun _ => true) (fun x => (timeBar x,preserved x))⟩
def specificWriting : Article "CA:12979" := ⟨adopt Procedure.claimGrounds⟩
def waiverDemand : Article "CA:12980" :=
  ⟨direct (fun p : Demand × Date => (timeBar p.1).stamp < p.2.stamp) (fun p => !preserved p.1)⟩
def denialNotice : Article "CA:12981" :=
  ⟨adopt (Procedure.disallowedNotice "Board mails notice at address on record, including partial denial")⟩
def commissionerReceives : Article "CA:12982" :=
  ⟨direct id (fun _ : Bool => "forthwith transmit claim with available information to board")⟩

theorem proceeds_reconcile (p : Demand) (h : agencyAllowed p) :
    (proceeds p).creditCents + (proceeds p).refundCents = p.collectedCents-p.lawfulCents ∧
    (proceeds p).creditCents ≤ p.dueAndPayableHereCents := by
  simp only [proceeds,h,ite_true]; omega

-- One monthly period ends on the monthly recurrence of the due day.
def endsOn (due paid : Date) :=
  let nominal := Procedure.months {paid with day := due.day} 0
  if paid.day ≤ nominal.day then nominal
  else Procedure.months {paid with day := due.day} 1
def startAccrual (due overpaid : Date) := California.Statute.tomorrow (endsOn due overpaid)
def endAccrual (credit : Bool) (creditInterestStops approval : Date) (advised : Option Date) :=
  if credit then creditInterestStops
  else Procedure.monthEndAfter (Procedure.earlier approval advised) 1
def noNinetyInterest (due actuallyRefundedOrCredited : Date) :=
  decide (Home.ordinal actuallyRefundedOrCredited ≤ Home.ordinal due+90)

structure Accrual where
  due : Date
  overpaid : Date
  credit : Bool
  creditInterestStops : Date
  claimApproval : Date
  advisedInWriting : Option Date
  actualSettlement : Date
  principalCents : Nat
  restorePriorAssessedInterestCents : Nat
  disallowed12984 : Bool
  ratesForEachEligiblePeriodAfterAnyWaiverBP : List Nat

def refundInterest (broker : Bool) (x : Accrual) :=
  let beginDate := startAccrual x.due x.overpaid
  let stop := endAccrual x.credit x.creditInterestStops x.claimApproval x.advisedInWriting
  let periods := x.ratesForEachEligiblePeriodAfterAnyWaiverBP
  let rates := if broker then List.replicate periods.length 1200 else periods
  let accrues := beginDate.stamp ≤ stop.stamp && !noNinetyInterest x.due x.actualSettlement &&
    !x.disallowed12984
  (beginDate,stop,(if accrues then simpleCents x.principalCents false rates else 0),
    x.restorePriorAssessedInterestCents)

def insurerOverpaid : Article "CA:12983" := ⟨direct (fun _ => true) (refundInterest false)⟩
def brokerOverpaid : Article "CA:12983.1" := ⟨direct (fun _ => true) (refundInterest true)⟩
def withinNinety : Article "CA:12983.5" :=
  ⟨direct (fun _ => true) (fun p : Date × Date => noNinetyInterest p.1 p.2)⟩
def noInterest : Article "CA:12984" := ⟨adopt Procedure.overpayment⟩

theorem refund_grace_different (x : Accrual) (broker : Bool) (h : noNinetyInterest x.due x.actualSettlement) :
    (refundInterest broker x).2.2 = (0,x.restorePriorAssessedInterestCents) := by simp [refundInterest,h]

end TaxLaw.Insurers
