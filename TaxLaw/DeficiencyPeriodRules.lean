import TaxLaw.RelatedAssessmentLimits
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

def eligibleMailingToday (q : DeficiencyIssue) :=
  (noticePeriod q).any (periodStillOpen q.facts.asOf) && !bankruptcyBansMailNow q.facts
def ordinaryNoticeRows (src : String) (q : DeficiencyIssue) : Plan Effect :=
  let x := q.facts
  let anchor := assessmentAnchor x
  let valid := clockFactsUsable x && anchor.isSome && !x.falseOrFraudulent
  let d := anchor.getD x.asOf
  let four := Procedure.months d 48
  let more := lastSixtyAdmission x
  let prior := fourYearNotice x
  let observed := noticePeriod q
  let ok := eligibleMailingToday q
  let stays := x.title11ProhibitedMailing.filterMap (fun p => suspensionUntil p 60 x.asOf)
  let paused := periodVerdict d four stays
  ⟨src,[
    [clause valid False (.instruction "Use the taxpayer's own filing and four years for mailing the proposed deficiency, subject to the express exceptions."),
     clause valid False (.deadline four),
     clause True False (limitEffect observed),
     clause x.returnOfIncomeSourceFiledOn.isSome False (.instruction "A return of a person from whom an item was received does not count as this taxpayer's filing."),
     clause (valid && ok && q.noticeMailedToday) False (.instruction "Today's mailing meets the notice time limit."),
     clause (valid && observed.isSome && (!ok || !q.noticeMailedToday)) False
       (.instruction "Absent another timely mailed notice or express exception, assessment and collection for this year are barred.")],
    [clause (valid && !stays.isEmpty) False (.instruction "Suspend the §19057(a) period during the Title 11 mailing prohibition and 60 days thereafter."),
     clause (valid && !stays.isEmpty && !paused.unresolved) False (.days (paused.last-civilDay four)),
     clause (valid && !stays.isEmpty) False (limitEffect prior),
     clause (bankruptcyBansMailNow x) False (.instruction "Title 11 prohibition is still in force on the proposed date.")],
    [clause (valid && more.isSome) (!x.amountInExcessOfOriginalOrAmendedReturn)
       (.instruction "For additional tax above the original or amended return, retain at least sixty days from receipt of the signed document."),
     clause (valid && more.isSome && x.amountInExcessOfOriginalOrAmendedReturn) False (.deadline (more.getD d))],
    [clause (eligibleExemptFiling x && valid) False (.instruction "Count the exempt-organization filing as this organization's return."),
     clause (eligibleExemptFiling x && valid) False (.deadline d)]]⟩
def omissionPeriodRows (src : String) (q : DeficiencyIssue) : Plan Effect :=
  let x := q.facts
  let active := clockFactsUsable x && (assessmentAnchor x).isSome && x.asOf.stamp ≥ 20251001
  let m := measureOmission x.omitted
  let sixth := (sixYearDay x).bind (fun d => withClosures d x.holidayClosures)
  let within := sixth.any (fun d => x.asOf.stamp ≤ d.stamp)
  ⟨src,[
    [clause (active && sixth.isSome) False (.deadline (sixth.getD x.asOf)),
     clause (active && within) (bankruptcyBansMailNow x) (.instruction "Six-year mailing window applies."),
     clause (active && within && q.corporation) False
       (.instruction "Within six years a corporate tax collection proceeding may be commenced in court without assessment, subject to independent litigation stays."),
     clause (!active || basisTransitionUnresolved x || (sixYearOmission x.omitted && sixth.isNone)) False
       (.review "Check filing and the SB 711 effective date, including potential revival of an expired period.")],
    [clause active False (.instruction "Compare countable omissions strictly to one quarter of gross income stated under these rules."),
     clause active False (.cents (Remedy.omission m))],
    [clause active False (.instruction "Use required business receipts or accruals before sales or service costs."),
     clause active False (.cents m.grossShownBeforeBusinessCosts)],
    [clause active False (.instruction "Count understatement from overstatements of unrecovered cost or basis."),
     clause active False (.cents m.grossUnderstatedForBasis)],
    [clause active False (.instruction "Exclude adequately disclosed nonbasis omissions, including those disclosed by an attachment."),
     clause active False (.cents m.adequatelyDisclosedOther)]]⟩
def furtherAssessmentRows (src : String) (q : DeficiencyIssue) : Plan Effect :=
  let conversion := src == "19061"
  let valid := if conversion then (affectedConversion q).isSome else internationalPeriod q
  let period := if conversion then conversionPeriod q else noticePeriod q
  ⟨src,[[clause valid False (limitEffect period),
         clause (valid && period.any (periodStillOpen q.facts.asOf)) False (.instruction
            (if conversion then "Assessment of the conversion deficiency remains open under the applicable state or federal conversion period."
             else "For this event or period, apply the later of the four years after required information reaches FTB and the enumerated assessment periods."))]]⟩

structure MissingReturnCase where
  -- For a proposal, use the facts at mailing. A later filing must not
  -- defeat rights already acquired by a timely protest.
  facts : AssessmentFacts
  proposedUnder19087 : Bool
  taxCents : Nat
  interestCents : Nat
  penaltiesCents : Nat
  protest : Option ProtestDocket
  deriving Repr, ToJson, FromJson
def missingReturnRows (src : String) (q : MissingReturnCase) : Plan Effect :=
  let trigger := clockFactsUsable q.facts && absenceOrFraud q.facts
  let total := q.taxCents + q.interestCents + q.penaltiesCents
  let proposed := trigger && q.proposedUnder19087
  let p := q.protest.filter (fun r => r.npa.validDateMailed == q.facts.asOf && r.proposedCents == total)
  let first := p.bind npaProtestPeriod
  let appeal := p.bind deficiencyAppealPeriod
  let heard := p.any (fun t => (protestedOn t).isSome && t.hearingRequestedInProtest)
  let byDate (d : Option Disputes.Timing) :=
     clause (proposed && d.isSome) False (Effect.deadline ((d.map (·.bySpecifiedOrLaw)).getD q.facts.asOf))
  ⟨src,[
    [clause trigger False (.instruction "At any time FTB may require a return or amended return under penalty of perjury, or estimate net income from available information and propose tax, interest and penalties."),
     clause trigger False (.instruction "Apply the delinquent tax rules of this part to the computed liabilities."),
     clause trigger False (.cents total),
     clause (!clockFactsUsable q.facts) False (.review "Verify the filing chronology and the relevant taxable year.")],
    [clause proposed False (.instruction "Taxpayer may protest, request an oral hearing and appeal FTB action to the board under §§19041–19048."),
     byDate first, clause (proposed && heard) False (.instruction "Grant the requested oral hearing on this protest."),
     byDate appeal,
     clause (proposed && q.protest.isSome && first.isNone) False (.review "Verify the proposal and protest dates.")]]⟩
def missing19087 : MissingReturnCase :=
  ⟨{npaFacts with dates := {npaFacts.dates with actualFiled := none},asOf := contestedPortion.npa.validDateMailed},
     true,8000,500,1500,some contestedPortion⟩
theorem absence_before_deadline_and_appeal :
    ¬absenceOrFraud {missing19087.facts with asOf := ⟨2022,4,15⟩} ∧
    ¬absenceOrFraud {npaFacts with falseOrFraudulent := true} ∧
    absenceOrFraud {npaFacts with falseOrFraudulent := true,intentToEvade := true} ∧
    claimAt (decidePlan (missingReturnRows "19087" missing19087)) 1 3 =
      some (.enacted (.deadline ⟨2025,5,1⟩)) := by decide +kernel
end TaxLaw.StateProcedureLaw
