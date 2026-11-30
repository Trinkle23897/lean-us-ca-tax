import TaxLaw.FaultInDeterminations
import TaxLaw.DeficiencyOffsets
import TaxLaw.DeficiencyAfterDeath
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure AgencyAssessment where
  agency : Agency
  actionDay : Date
  made : Bool
  noticePeriod : NoticeLimitation
  supplier : Bool
  fuelUser : Bool
  unsatisfactoryReturn : Bool
  unsatisfactoryAmount : Bool
  requiredToFile : Bool
  paidNothingWhenDue : Bool
  authorizedCollectionForOtherStateAgency : Bool
  authorizedToCollectWithoutReturn : Bool
  discontinued : Option Date
  liabilityFromDiscontinuedBusiness : Bool
  specialEstateRequest : Option EstateRequest
  ledger : CrossPeriodBalance
  deriving Repr, ToJson, FromJson
def deficiencyOffice (src : String) : Agency :=
  if ["41070","41080","43201","43201.01","45201","50113","55061"].contains src then .department else .board
def governingFamily (src : String) (q : AgencyAssessment) :=
  let t := q.noticePeriod.period
  let handling := generatingOrHandlingFee t.hazardousChargeUnder t.statutoryDue
  q.agency == deficiencyOffice src && q.actionDay.valid && t.statutoryDue.valid &&
    (src != "43201" || !handling) && (src != "43201.01" || handling) &&
    (!["7660","7670"].contains src || q.supplier) && (src != "8801" || q.fuelUser)
def cessationProvision (src : String) : Option String :=
  match src with
  | "6481" | "6511" => some "6487" | "38421" => some "38417" | "46251" => some "46203"
  | "46201" => some "46204" | "60310" => some "60315" | "7670" => some "7675"
  | "8776" => some "8782" | _ => none
def discontinuedBusiness (q : AgencyAssessment) :=
  q.liabilityFromDiscontinuedBusiness && q.discontinued.any (fun d => d.valid && d.stamp ≤ q.actionDay.stamp)
def cessationPermits (src : String) (q : AgencyAssessment) : Option Bool := do
  if !discontinuedBusiness q then return false
  let some basis := cessationProvision src | return false
  if basis == "46204" then
    let req ← q.specialEstateRequest
    guard (expeditedNotice req)
    return timelyService {req with served := some q.actionDay}
  let limit := q.noticePeriod
  let t := limit.period
  let filed := t.filed.filter (fun d => d.stamp ≤ q.actionDay.stamp)
  statuteWindow basis {limit with period := {t with filed}, notice := {limit.notice with day := q.actionDay}}
def unpaidOrUnreported (q : AgencyAssessment) :=
  let t := q.noticePeriod.period
  t.statutoryDue.stamp < q.actionDay.stamp &&
    (q.paidNothingWhenDue || (q.requiredToFile && t.filed.all (fun d => d.valid && q.actionDay.stamp < d.stamp)))
def dissatisfiedWithFiling (src : String) (q : AgencyAssessment) :=
  let filed := q.noticePeriod.period.filed.any (fun d => d.valid && d.stamp ≤ q.actionDay.stamp)
  let permitAmount := !["30201","60310","7670","8776"].contains src
  (filed && q.unsatisfactoryReturn) || (permitAmount && q.unsatisfactoryAmount)
def agencyDetermination (src : String) (q : AgencyAssessment) :=
  let mayUseDefault := ["43201","43201.01","45201","50113","55061"].contains src
  governingFamily src q && (dissatisfiedWithFiling src q || (mayUseDefault && unpaidOrUnreported q) ||
    cessationPermits src q == some true)
def mayIssueSeparateBill (src : String) (q : AgencyAssessment) :=
  governingFamily src q && (["43201","43201.01","55061"].contains src && q.authorizedCollectionForOtherStateAgency ||
      src == "55061" && !q.requiredToFile && q.authorizedToCollectWithoutReturn)
def cessationClauses (src : String) (q : AgencyAssessment) :=
  let eligible := governingFamily src q && discontinuedBusiness q && (cessationProvision src).isSome
  let within := cessationPermits src q
  [clause (eligible && within == some true) False
     (Effect.instruction "May determine discontinued business liability during the specified period even before its due date."),
   clause (eligible && within.isNone) False (.review
     (if src == "46201" then "Check the printed §46204 decedent-request period before using the discontinued-business exception."
      else "Verify applicable period, extensions and business closing dates."))]
def assessmentClauses (src : String) (q : AgencyAssessment) :=
  let may := agencyDetermination src q
  let periods := if ["30201","8776"].contains src then "month" else "period"
  [clause may False (Effect.instruction (agencyName (deficiencyOffice src) ++
      " may determine from available information. One or more determinations may cover one or more " ++ periods ++ "s.")),
   clause (may && q.made) False (.cents q.ledger.current.liabilityExcludingPenaltiesCents),
   clause (mayIssueSeparateBill src q) False (.instruction "Department may issue a determination or similar collection bill."),
   clause (governingFamily src q && q.made && !may && !mayIssueSeparateBill src q) False
     (.review "Verify the grounds for the reported determination.")] ++
    cessationClauses src q
def standaloneDetermination (src : String) (q : AgencyAssessment) : Plan Effect :=
  ⟨src,[assessmentClauses src q]⟩
def handlingChargeClauses (active : Bool) (q : AgencyAssessment) :=
  let t := q.noticePeriod.period
  let charge := handlingPenalty q.ledger.current.liabilityExcludingPenaltiesCents t.hazardousChargeUnder
     t.statutoryDue q.actionDay t.cause
  let liable := active && charge.any (· > 0)
  [clause liable False (Effect.instruction "Willful or knowing misinformation or withholding caused a payment deficiency."),
   clause liable False (.rate 30000 1),
   clause liable False (.cents (charge.getD 0)),
   clause (active && beforeAssessmentChange q.actionDay) False
     (.instruction "Apply the pre-SB 166 text in effect from January 2025. Confirm the agency's finding."),
   clause (active && charge.isNone) False (.review "Confirm the applicable version, HSC fee and dates.") ]
def completeDetermination (src : String) (q : AgencyAssessment) : Plan Effect :=
  let made := q.made && (agencyDetermination src q || mayIssueSeparateBill src q)
  let t := q.noticePeriod.period
  let amounts := {q.ledger.current with periodEnding := t.periodEnding}
  let base := amounts.liabilityExcludingPenaltiesCents
  let fault : AssessedConduct := ⟨made,base,.none,t.cause,q.noticePeriod.notice.position⟩
  let misconduct :=
    if src == "43201.01" then handlingPenalty base t.hazardousChargeUnder t.statutoryDue q.actionDay t.cause
    else some (faultAmount src .evasion fault)
  let penalties := faultAmount src .neglect fault + misconduct.getD 0
  let ledger := {q.ledger with current := amounts, assessedPenaltiesCents := max q.ledger.assessedPenaltiesCents penalties}
  let calculate := assessmentClauses src q ++ offsetClauses src (made && misconduct.isSome) ledger
  let interest := deficiencyInterestClauses src made amounts
  let neglect := faultTerms src .neglect fault
  let fraud := faultTerms src .evasion fault
  let notice := q.noticePeriod.notice
  let service := determinationNotices src (governingFamily src q && q.made)
      {notice with written := notice.written && q.actionDay.stamp ≤ notice.day.stamp}
  let ordinary := [calculate ++ interest,neglect,fraud] ++ service
  let special := generatingOrHandlingFee t.hazardousChargeUnder t.statutoryDue
  ⟨src,if src == "46201" then [calculate,interest,neglect,fraud]
       else if src == "43201" then ordinary ++
          [directRow special "Apply §43201.01 for the listed HSC fee and a return or payment due from November 30, 2024."]
       else if src == "43201.01" then
          [calculate ++ interest,neglect,handlingChargeClauses made q,
           directRow made "These penalties supplement other penalties under this part despite other per-payment or return limits."] ++
          service ++ [directRow special "Applies to HSC §25205.5 or former §25205.5.2 fees for returns or payments due from November 30, 2024."]
       else ordinary⟩
def sampleAssessment (actor : Agency) (role : RecipientPosition) : AgencyAssessment :=
  let t := {ordinaryLimitFacts with
    periodEnding := exampleBalance.periodEnding
    statutoryDue := exampleBalance.paymentDue
    filed := some ⟨2025,4,24⟩
    cause := faultExample.cause}
  let delivery := {assessmentExample role with day := ⟨2025,5,9⟩, issuer := actor}
  ⟨actor,⟨2025,5,3⟩,true,⟨t,delivery,[]⟩,true,true,true,true,true,false,false,false,none,false,none,comparativeOffset⟩
def generatingExample : AgencyAssessment :=
  let a := sampleAssessment .department .feePayer
  {a with noticePeriod := {a.noticePeriod with period := {a.noticePeriod.period with hazardousChargeUnder := "25205.5"}}}
theorem independent_billing_and_waste_scope :
    let q := {sampleAssessment .department .feePayer with requiredToFile := false, authorizedToCollectWithoutReturn := true}
    mayIssueSeparateBill "55061" q ∧ !mayIssueSeparateBill "45201" q ∧
    !agencyDetermination "43201" generatingExample ∧ agencyDetermination "43201.01" generatingExample :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
