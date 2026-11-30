import TaxLaw.ExcisePaymentPlan
import TaxLaw.ExciseAbatement

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure StaffDelay where
  periodBegan : Date
  reportedTimely : Bool
  failedPayment : Bool
  employeeActingOfficially : Bool
  unreasonableError : Bool
  unreasonableDelay : Bool
  causedNonpaymentEvenInPart : Bool
  payerMateriallyContributedByActOrOmission : Bool
  reliefRequested : Bool
  swornGroundsSubmitted : Bool
  additionalRequestedDetailsSupplied : Bool
  imposedInterestCents : Nat
  deriving Repr, ToJson, FromJson
def staffAtFault (q : StaffDelay) :=
  q.failedPayment && q.employeeActingOfficially && (q.unreasonableError || q.unreasonableDelay) &&
    q.causedNonpaymentEvenInPart && !q.payerMateriallyContributedByActOrOmission
def eligibleDelay (needsReport : Bool) (q : StaffDelay) :=
  staffAtFault q && (!needsReport || q.reportedTimely) &&
    q.periodBegan.valid && q.periodBegan.year ≥ 2000
def employeeErrorRows (src : String) (needsReport : Bool) (q : StaffDelay) : Plan Effect :=
  let may := eligibleDelay needsReport q
  ⟨src,[
    [clause may False (.instruction "May relieve some or all of the interest imposed by this part."),
     clause may False (.cents q.imposedInterestCents),
     clause (needsReport && !q.reportedTimely) False (.instruction "A timely report is required.")],
    directRow q.payerMateriallyContributedByActOrOmission "Significant payer contribution excludes this error or delay.",
    directRow (q.reliefRequested && !(q.swornGroundsSubmitted && q.additionalRequestedDetailsSupplied))
       "Submit the grounds under penalty of perjury and all other information required by the agency.",
    directRow (q.periodBegan.valid && q.periodBegan.year ≥ 2000) "Liability arose in an eligible period."]⟩
def staffError : StaffDelay :=
  ⟨⟨2000,1,1⟩,false,true,true,false,true,true,false,true,true,false,4050⟩
theorem delay_requires_report_in_two_acts :
    eligibleDelay false staffError ∧ eligibleDelay true staffError = false ∧
    eligibleDelay false {staffError with payerMateriallyContributedByActOrOmission := true} = false :=
  by decide +kernel

inductive MissedDuty where
  | report | taxReturn | payment | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure WrittenReliance where
  failure : MissedDuty
  sameRequester : Bool
  fullyDisclosedSpecificWrittenRequest : Bool
  writtenTaxabilityOrConditionsReply : Bool
  agencyFoundReasonableRelianceCausingFailure : Bool
  subjectTransaction : Date
  writtenChangeSent : Option Date
  invalidatingLawRuleOrFinalJudgment : Option Date
  seekingRelief : Bool
  requestCopy : Bool
  replyCopy : Bool
  swornGrounds : Bool
  allOtherRequiredInformation : Bool
  liabilityCents : Nat
  relatedPenaltyCents : Nat
  relatedInterestCents : Nat
  deriving Repr, ToJson, FromJson
def beforeInvalidation (whenEvent : Date) (limit : Option Date) :=
  whenEvent.valid && limit.all (fun d => d.valid && whenEvent.stamp < d.stamp)
def papersComplete (q : WrittenReliance) :=
  q.requestCopy && q.replyCopy && q.swornGrounds && q.allOtherRequiredInformation
def writtenFacts (duties : List MissedDuty) (q : WrittenReliance) : ElectronicExcise.Written :=
  ⟨⟨q.fullyDisclosedSpecificWrittenRequest,q.fullyDisclosedSpecificWrittenRequest,q.writtenTaxabilityOrConditionsReply,
     q.agencyFoundReasonableRelianceCausingFailure,duties.contains q.failure,
     q.liabilityCents,q.relatedPenaltyCents+q.relatedInterestCents,0⟩,
    q.agencyFoundReasonableRelianceCausingFailure,papersComplete q,q.subjectTransaction,
    q.writtenChangeSent,q.invalidatingLawRuleOrFinalJudgment⟩
def writtenCeiling (duties : List MissedDuty) (q : WrittenReliance) :=
  let eligible := q.sameRequester && q.subjectTransaction.valid &&
    q.writtenChangeSent.all Date.valid && q.invalidatingLawRuleOrFinalJudgment.all Date.valid
  (ElectronicExcise.requestRelief eligible (writtenFacts duties q)).map (fun amount => amount.1+amount.2)

def relianceRows (src object : String) (duties : List MissedDuty) (q : WrittenReliance) : Plan Effect :=
  let beforeChange := beforeInvalidation q.subjectTransaction q.writtenChangeSent
  let beforeLaw := beforeInvalidation q.subjectTransaction q.invalidatingLawRuleOrFinalJudgment
  let need (item : Bool) := directRow (q.seekingRelief && !item)
  let available := writtenCeiling duties q
  ⟨src,[
    [clause available.isSome False
       (.instruction ("May relieve the " ++ object ++ " and related penalty or interest on this activity or transaction.")),
     clause available.isSome False (.cents (available.getD 0))],
    directRow (duties.contains q.failure && q.sameRequester && q.agencyFoundReasonableRelianceCausingFailure &&
      q.fullyDisclosedSpecificWrittenRequest && q.writtenTaxabilityOrConditionsReply && beforeChange && beforeLaw)
       "Conduct meets the substantive written-reliance conditions.",
    directRow q.fullyDisclosedSpecificWrittenRequest "Specific written request fully described the transaction's facts.",
    directRow q.writtenTaxabilityOrConditionsReply "Agency replied in writing whether, or on what conditions, liability applies.",
    directRow (beforeChange && beforeLaw) "Transaction within both temporal limits.",
    directRow beforeChange "Transaction predates any written rescission or modification sent to this person.",
    directRow beforeLaw "Transaction predates any invalidating statutory, constitutional, regulatory or final judicial change.",
    need (papersComplete q) "Complete the relief application.",
    need (q.requestCopy && q.replyCopy) "File copies of both the request and the agency's written advice.",
    need q.swornGrounds "File the grounds under penalty of perjury.",
    need q.allOtherRequiredInformation "File other information required by the agency.",
    directRow (!q.sameRequester) "Only the original requester may rely on this advice."]⟩
def paymentAdvice : WrittenReliance :=
  ⟨.payment,true,true,true,true,⟨2025,1,1⟩,some ⟨2025,1,2⟩,none,true,true,true,true,true,12005,701,301⟩
theorem rescission_day_and_requester :
    writtenCeiling [.payment] paymentAdvice = some 13007 ∧
    writtenCeiling [.payment] {paymentAdvice with writtenChangeSent := some ⟨2025,1,1⟩} = none ∧
    writtenCeiling [.payment] {paymentAdvice with sameRequester := false} = none := by decide +kernel

structure LicenseWarning where
  sectionUnder : String
  preliminaryNoticeMailed : Option Date
  statesDefiniteSuspensionDate : Bool
  definiteDate : Date
  deriving Repr, ToJson, FromJson
def sufficientWarning (q : LicenseWarning) :=
  q.statesDefiniteSuspensionDate && q.definiteDate.valid &&
    q.preliminaryNoticeMailed.any (fun d => d.valid && civilDay d + 60 ≤ civilDay q.definiteDate)
def licenseWarningRows (src document : String) (sections : List String) (q : LicenseWarning) : Plan Effect :=
  ⟨src,[[clause (sections.contains q.sectionUnder) (sufficientWarning q)
      (.instruction ("Do not revoke or suspend the " ++ document ++
       " without preliminary mail stating a definite suspension date at least 60 days after mailing."))]]⟩
theorem suspension_notice_boundary :
    let q : LicenseWarning := ⟨"30144",some ⟨2025,1,1⟩,true,⟨2025,3,2⟩⟩
    sufficientWarning q ∧ sufficientWarning {q with definiteDate := ⟨2025,3,1⟩} = false := by
  decide +kernel

end TaxLaw.StateProcedureLaw
