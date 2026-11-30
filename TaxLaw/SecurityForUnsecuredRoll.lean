import TaxLaw.AssessmentJudgment
import TaxLaw.DatingUnsecuredPenalties

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure UnsecuredProcess where
  belongsOrAssessedToDebtor : Bool
  personalProperty : Bool
  improvement : Bool
  possessoryInterest : Bool
  tax : Nat
  penalties : Nat
  delinquency : Date
  challengedOn : Date
  collectorFindsProbableLoss : Bool
  swornGroundsFiledWithClerkBeforehand : Bool
  takingUnder2953 : Bool
  assesseeSuperiorWrit : Bool
  allegesNoGround : Bool
  allegesFalseDeclaration : Bool
  allegesSufficientFunds : Bool
  bondWithCollector : Option Nat
  proofInCourt : Bool
  advertising : Nat
  sheriffAllowance : Nat
  eachTakingCharge : List Nat
  otherIncurred : Nat
  deriving Repr, ToJson, FromJson
def unsecuredProcessCost (s : UnsecuredProcess) :=
  s.advertising+s.sheriffAllowance+(s.eachTakingCharge.map (min 1500)).sum+s.otherIncurred
def unsecuredProcessRows (src : String) (s : UnsecuredProcess) : Plan RegionalEffect :=
  let kind := s.belongsOrAssessedToDebtor && (s.personalProperty || s.improvement || s.possessoryInterest)
  let afterDue := s.challengedOn.stamp>s.delinquency.stamp
  let prior := s.collectorFindsProbableLoss && s.swornGroundsFiledWithClerkBeforehand
  let allowed := kind && s.tax>0 && s.delinquency.valid && s.challengedOn.valid && (afterDue || prior)
  let cost := unsecuredProcessCost s
  let alleged := s.allegesNoGround && s.allegesFalseDeclaration && s.allegesSufficientFunds
  let motion := s.takingUnder2953 && s.assesseeSuperiorWrit && alleged
  let bond := s.tax+cost
  let secured := motion && s.bondWithCollector.any (·≥bond)
  let rows := match src with
    | "2951" => [regionalRow (kind && s.tax>0) "Subject to seizure and sale for unsecured tax.",parcelTest s.personalProperty,
      parcelTest s.improvement,parcelTest s.possessoryInterest]
    | "2953" => [regionalRow allowed "Timing condition satisfied." ++ regionalRow (!afterDue) "Require necessity and prior perjury declaration of grounds to board clerk.",
      regionalRow (prior && !afterDue) "Give assessee copy at seizure."]
    | "2954" => [regionalRow motion "Assessee may seek prohibition or mandate in superior court.",parcelTest s.allegesNoGround,
      parcelTest s.allegesFalseDeclaration,parcelTest s.allegesSufficientFunds,
      regionalAmount motion bond ++ regionalRow secured "Release property upon bond filing with collector." ++
        regionalRow (secured && s.proofInCourt) "May maintain writ."]
    | _ => [regionalRow allowed "Public auction sufficient to meet tax, penalties and costs." ++ regionalAmount allowed (s.tax+s.penalties+cost),
      regionalAmount true cost,regionalAmount true s.advertising,regionalAmount true s.sheriffAllowance,
      regionalAmount true (s.eachTakingCharge.map (min 1500)).sum,regionalRow (cost>0) "Include incurred costs in subsequent payments."]
  ⟨src,rows⟩
def costOfAttachment : UnsecuredProcess :=
  ⟨true,false,false,true,110000,0,⟨2026,8,31⟩,⟨2026,8,2⟩,true,true,true,true,true,true,true,some 114000,true,2000,500,[1600],0⟩
structure EarlyUnsecuredSuit where
  delinquency : Date
  filed : Date
  necessaryInCollectorOpinion : Bool
  swornGroundsInComplaint : Bool
  appliedForWrit : Bool
  due : Nat
  bondInCourt : Option Nat
  courtFindsUnnecessary : Bool
  paymentRequiredForRelease : Bool
  paid : Option Date
  interestDaysPerYear : Nat
  dismissed : Bool
  unpaidAfterDelinquency : Bool
  courtOrderedCostsIncludingCounsel : Nat
  subsequentCountyCosts : Nat
  penaltiesAndCosts : Nat
  precedenceRequested : Bool
  deriving Repr, ToJson, FromJson
def earlySuitRows (src : String) (s : EarlyUnsecuredSuit) : Plan RegionalEffect :=
  let early := s.filed.valid && s.delinquency.valid && s.filed.stamp<s.delinquency.stamp
  let ok := early && s.necessaryInCollectorOpinion && s.swornGroundsInComplaint
  let adverse := early && s.courtFindsUnnecessary
  let repaid := s.paid.any (withinProgram s.filed s.delinquency)
  let complete := adverse && (!s.paymentRequiredForRelease || repaid)
  let days := civilDay s.delinquency-civilDay (s.paid.getD s.delinquency)
  let earns := adverse && s.paymentRequiredForRelease && repaid && s.interestDaysPerYear>0
  let reverse := early && s.dismissed && !s.paymentRequiredForRelease && s.unpaidAfterDelinquency
  ⟨src,[regionalRow ok "Collector may bring early recovery suit." ++
    regionalRow (ok && s.appliedForWrit) "Entitled to ex parte attachment only sufficient for tax.",
    regionalRow (early && s.bondInCourt.any (·≥s.due)) "Assessee may petition release.",
    regionalRow adverse "County pays all suit costs including attorney fees. Court may condition surety release on payment." ++
      regionalAmount adverse s.courtOrderedCostsIncludingCounsel ++ regionalRow complete "Release sureties." ++
      measured earns ((s.due : Rat)*7*days/(100*s.interestDaysPerYear)),
    regionalAmount reverse (s.due+s.penaltiesAndCosts+s.courtOrderedCostsIncludingCounsel+s.subsequentCountyCosts),
    regionalRow (early && s.precedenceRequested) "Expedite setting and hearing subject to other statutory priorities."]⟩
structure UnsecuredCertificate where
  delinquency : Date
  mailed : Option Date
  registeredToLastAddress : Bool
  filed : Date
  unpaidAtNextMonthEnd : Bool
  stillDueTaxInterestPenalty : Nat
  noticeNameDescriptionValue : Bool
  noticeJudgmentFutureChargesAndFee : Bool
  certificateAttestsStatesAndRequests : Bool
  lawfulLevy : Bool
  additionalPenalty : Nat
  legalCancellation : Bool
  paidInFull : Bool
  satisfactionRecorded : Bool
  fee27361_3 : Nat
  delinquentVessel : Bool
  ownerWritten : Option Date
  dmvWritten : Bool
  lienSaleApplication : Bool
  deriving Repr, ToJson, FromJson
def certificateEarliest (s : UnsecuredCertificate) :=
  OwnerRedemption.laterDate (California.Statute.plusDays 1 (UnsecuredBooks.lastFollowing s.delinquency))
    (California.Statute.plusDays 10 (s.mailed.getD s.delinquency))
def unsecuredCertificateRows (src : String) (s : UnsecuredCertificate) : Plan RegionalEffect :=
  let earliest := certificateEarliest s
  let notice := s.mailed.any Date.valid && s.registeredToLastAddress && s.noticeNameDescriptionValue && s.noticeJudgmentFutureChargesAndFee
  let allowed := s.delinquency.valid && s.unpaidAtNextMonthEnd && s.stillDueTaxInterestPenalty>0 && notice &&
    s.certificateAttestsStatesAndRequests && s.lawfulLevy && paidByDate s.filed (some earliest)
  let fee := UnsecuredBooks.feeOnRelease s.satisfactionRecorded s.legalCancellation s.paidInFull s.fee27361_3
  let endOn := California.Statute.plusDays 30 s.delinquency
  let sent := s.delinquentVessel && s.ownerWritten.any (withinProgram s.delinquency endOn)
  let filed := sent && s.dmvWritten
  let say := regionalRow true
  let rows := match src with
    | "3101" => [startsOn (s.delinquency.valid && s.mailed.any Date.valid) earliest ++ regionalRow allowed "May file certificate with court clerk without fee.",
      say "Attest registered mailing of intent at least 10 days earlier to last known address.",
      say "Attest notice contents.",say "Assessee name.",say "Property description.",say "Assessed value.",
      say "Judgment for unpaid amount at filing.",say "Warn of continuing penalties and added bond premiums and enforcement costs.",
      say "Recording fee for satisfaction." ++ regionalAmount true s.fee27361_3,say "State assessee name.",
      regionalAmount true s.stillDueTaxInterestPenalty,say "Attest compliant levy and computation.",say "Request judgment issuance and entry."]
    | "3107" => [regionalRow (fee.isSome && !s.legalCancellation) "Satisfied and lien removed on recording. May collect and transmit statutory fee with release documents." ++
      regionalAmount (!s.legalCancellation) (s.stillDueTaxInterestPenalty+s.additionalPenalty+s.fee27361_3),
      regionalRow (fee.isSome && s.legalCancellation) "Canceled tax and recorded satisfaction. Remove lien without recording fee."]
    | _ => [dueOn (s.delinquentVessel && s.delinquency.valid) endOn ++
      regionalRow s.delinquentVessel "May give owners written warning of DMV number renewal and title transfer hold until paid.",
      regionalRow sent "Notify DMV in writing for recordation." ++
        regionalRow (filed && s.lienSaleApplication && !s.paidInFull && !s.legalCancellation) "DMV notifies lien sale applicant of outstanding lien.",
      regionalRow (filed && (s.paidInFull || s.legalCancellation)) "Send DMV written satisfaction notice."]
  ⟨src,rows⟩
def vesselOrOtherTax : UnsecuredCertificate :=
  ⟨⟨2026,8,31⟩,some ⟨2026,9,21⟩,true,⟨2026,10,1⟩,true,250000,true,true,true,true,4500,false,false,false,1700,
    true,some ⟨2026,9,30⟩,true,true⟩
theorem certificate_after_month_and_notice :
    certificateEarliest vesselOrOtherTax = ⟨2026,10,1⟩ ∧
    certificateEarliest {vesselOrOtherTax with mailed := some ⟨2026,9,22⟩} = ⟨2026,10,2⟩ := by decide +kernel
end TaxLaw.StateProcedureLaw
