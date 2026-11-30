import TaxLaw.FranchiseAppealDuties
import TaxLaw.ResidenceChallenge
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

def challengedPrincipal (q : RefundDocket) : LiteralLaw.IncomeSuit :=
  ⟨q.steps,q.claimsAssessedTaxVoid,q.paidCents > 0 && q.payment.on.stamp ≤ q.steps.brought.stamp,
   q.paidCents,q.denial.isSome && q.steps.disallowed > 0⟩
def pastPaymentLimit (q : RefundDocket) :=
  q.originalPartial.all (fun p =>
    q.steps.recoverySought ≤ q.paidCents - excludedBySevenYears p q.payment.on)
def timelyTaxAction (q : RefundDocket) :=
  observedDocket false q && pastPaymentLimit q && LiteralLaw.afterDenied (challengedPrincipal q) &&
     (refundSuitEnds q).any (fun last => q.steps.brought.stamp ≤ last.stamp)
def timelyInterestAction (q : RefundDocket) :=
  let x := q.steps
  observedDocket true q && q.denial.isSome && x.disallowed > 0 && x.taxpayerSuingOnRefundClaim &&
    LiteralLaw.recoveryTerms x .franchise x.overpaymentClaimed && !inAppeal true q &&
    (interestSuitEnds q).any (fun last => x.brought.stamp ≤ last.stamp)
def taxOrInterestSilence (interest : Bool) (q : RefundDocket) :=
  let x := if interest then {q.steps with bankruptcySubstitution505 := false} else q.steps
  observedDocket interest q && (interest || pastPaymentLimit q) && LiteralLaw.beforeNotice .ftb x
def lateTaxAction (q : RefundDocket) :=
  (refundNotice q).isSome && q.steps.noPriorTimelyAction && !inAppeal false q &&
    (refundSuitEnds q).any (fun last => last.stamp < q.steps.brought.stamp)
def refundCourtRows (src : String) (q : RefundDocket) : Plan Effect :=
  let interest := src == "19347" || src == "19348"
  let valid := observedDocket interest q
  let x := q.steps
  let last := if interest then interestSuitEnds q else refundSuitEnds q
  let timely := if interest then timelyInterestAction q else timelyTaxAction q
  let silence := taxOrInterestSilence interest q
  let pending := inAppeal interest q
  let row :=
    if src == "19382" then
       [clause timely False (Effect.instruction "After payment and denial the taxpayer contesting the assessed tax may sue FTB on the refund grounds for all or part of the amount paid."),
        clause timely False (.cents x.recoverySought),
        clause silence False (.instruction "§19385 provides the separate pre-notice action for prolonged silence.")]
    else if src == "19385" || src == "19348" then
       [clause valid False (.deadline (waitingEnds interest q)),
        clause silence False (.instruction (if interest then
           "Before notice of disallowance, treat the claimed interest as disallowed and sue FTB for the interest on those grounds."
           else "Before notice of action, treat the claim as disallowed and sue FTB on the claim grounds to recover all or part of the claimed overpayment.")),
        clause silence False (.cents x.recoverySought),
        clause (valid && !interest && x.bankruptcySubstitution505) False (.days 120)]
    else if src == "19390" then
        directRow (lateTaxAction q) "No timely action. Recovery of this tax is barred."
    else
       [clause valid False (.instruction (if interest then
           "Allow 90 days from the disallowance notice mailing or, upon appeal, from finality under §19346, including decision, opinion or dismissal."
           else "Use the latest of four years from the prescribed return date, one from payment, 90 days from claim notice or 90 days from finality of the appeal, including decision, opinion or dismissal.")),
        clause last.isSome False (.deadline (last.getD x.brought)),
        clause timely False (.instruction (if interest then "The taxpayer may sue FTB for the interest on its asserted grounds."
           else "Within the §19382 filing period on these dates.")),
        clause pending False (.review "Recalculate at finality of the appeal."),
        clause (valid && !pending && (refundNotice q).isSome && last.isNone) False
            (.review "Check applicable closure calendar and disallowance dates.") ]
  ⟨src,[row ++ [clause (!valid) False (.review "Confirm claim, payment, notice, appeal dates and closures.")]]⟩
def creditSuitRows (src : String) (q : LiteralLaw.AppliedCredit) : Plan Effect :=
    let credited := (LiteralLaw.deemedPayment q).join
    ⟨src,[[clause credited.isSome False (.instruction "The liability satisfied by credit counts as paid for the refund suit on the credit allowance date."),
            clause credited.isSome False (.deadline (credited.getD q.allowed))]]⟩

inductive ComplaintRecipient where
  | ftb | executiveOfficer | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure RefundComplaint where
  refundArticleActionAgainstFTB : Bool
  commenced : Bool
  servedComplaintOn : ComplaintRecipient
  servedSummonsOn : ComplaintRecipient
  secondComplaintToFTB : Bool
  secondSummonsToFTB : Bool
  filedForum : LiteralLaw.District
  trialForum : Option LiteralLaw.District
  deriving Repr, ToJson, FromJson
def servedRefundComplaint (q : RefundComplaint) :=
  q.servedComplaintOn != .other && q.servedSummonsOn == q.servedComplaintOn
def refundComplaintForum (q : RefundComplaint) :=
  q.filedForum.inForum .city && q.trialForum.all (fun v => v.inForum .city)
def complaintRows (src : String) (q : RefundComplaint) : Plan Effect :=
    let active := q.refundArticleActionAgainstFTB && q.commenced
    let row :=
      if src == "19387" then
         [clause active False (Effect.instruction "Serve complaint and summons upon the FTB or executive officer. Furnish another copy of both to FTB."),
          clause (active && servedRefundComplaint q) False (.instruction "Served both instruments."),
          clause (active && !servedRefundComplaint q) False (.review "Verify service of both papers on FTB or its executive officer."),
          clause (active && !(q.secondComplaintToFTB && q.secondSummonsToFTB)) False
             (.instruction "Additional copies remain due. That requirement is nonjurisdictional.")]
      else if src == "19388" then
         [clause q.refundArticleActionAgainstFTB False (.instruction "Commence and try in a city or city and county where the Attorney General has an office."),
          clause (active && !refundComplaintForum q) False (.review "Review filing and trial venues, including the §19381 residence procedure.")]
      else directRow active "The Attorney General or FTB counsel must defend."
    ⟨src,[row]⟩
def complaintExample : RefundComplaint :=
   ⟨true,true,.executiveOfficer,.executiveOfficer,true,false,⟨true,true,true,true⟩,none⟩
def suitCredit : LiteralLaw.AppliedCredit := ⟨true,⟨2025,8,1⟩,⟨2024,4,15⟩⟩
def delayedDocket (day : Date) :=
  {contestedIncomeRefund with steps := {contestedIncomeRefund.steps with brought := day}}
theorem distinct_interest_and_tax_periods :
    timelyInterestAction (delayedDocket ⟨2026,3,31⟩) ∧
    !timelyInterestAction (delayedDocket ⟨2026,4,1⟩) ∧ timelyTaxAction (delayedDocket ⟨2026,4,1⟩) ∧
    !lateTaxAction (delayedDocket ⟨2029,4,15⟩) ∧ lateTaxAction (delayedDocket ⟨2029,4,16⟩) ∧
    !lateTaxAction {(delayedDocket ⟨2029,4,16⟩) with courtClosures := some []} :=
  by decide +kernel
theorem same_day_mail_and_bankruptcy :
    let s := silentIncomeRefund
    let d : Date := ⟨2025,8,20⟩
    let q := {s with steps := {s.steps with
      brought := d, agencyNoticeMailed := some d
      bankruptcySubstitution505 := true, sameDayMailBeforeAction := some false}}
    taxOrInterestSilence false q ∧ !taxOrInterestSilence true q ∧
    !taxOrInterestSilence false {q with steps := {q.steps with sameDayMailBeforeAction := some true}} ∧
    !taxOrInterestSilence false {q with steps := {q.steps with suitGrounds := [3]}} := by decide +kernel
theorem service_and_deemed_payment :
    servedRefundComplaint complaintExample ∧
    !refundComplaintForum {complaintExample with trialForum := some ⟨true,true,false,true⟩} ∧
    claimAt (decidePlan (creditSuitRows "19383" suitCredit)) 0 1 =
      some (.enacted (.deadline ⟨2025,8,1⟩)) := by decide +kernel

def residenceContestRows (src : String) (q : LiteralLaw.ResidenceCase) : Plan Effect :=
  let orders := LiteralLaw.residenceEffect q
  let limit := q.appealFinal.map (California.Statute.plusDays 60)
  ⟨src,[[clause (LiteralLaw.barredProcess q.courtProcess) False
     (.instruction "General injunction, mandate and other legal or equitable process to prevent assessment or collection are barred."),
    clause (orders.isSome && LiteralLaw.residentCase q && limit.isSome) False (.deadline (limit.getD q.asOf)),
    clause (orders.any (·.maySeekResidenceDeterminationNow)) False
      (.instruction "Individual may bring an action against the FTB in Sacramento, Los Angeles or San Francisco Superior Court on protest grounds to determine residence for the noticed years."),
    clause (orders.any (·.protectedFromCollectionOnSoleResidenceBasis)) False
      (.instruction "Suspend ordinary collection based solely upon residence through the 60-day period and any qualifying pending action."),
    clause (orders.isSome && LiteralLaw.residentCase q && q.collectionUnderJeopardyProvisions) False
      (.instruction "Jeopardy collection excepted from this residence stay."),
    clause orders.isNone False (.review "Check the appeal, residence action, dates and pendency.")]]⟩
def residenceOnlyCase : LiteralLaw.ResidenceCase :=
   ⟨⟨true,.state,.collect,.otherTax,true,false,false,false⟩,true,true,true,some ⟨2025,1,13⟩,
    ⟨2025,3,18⟩,some ⟨2025,3,14⟩,.losAngeles,true,true,true,true,false⟩
theorem residence_pendency_exception :
    let q := residenceOnlyCase
    LiteralLaw.residenceEffect q = some ⟨true,false,true⟩ ∧
    LiteralLaw.residenceEffect {q with actionFiled := some ⟨2025,3,18⟩} = some ⟨true,false,false⟩ ∧
    LiteralLaw.residenceEffect {q with collectionUnderJeopardyProvisions := true} = some ⟨true,false,false⟩ :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
