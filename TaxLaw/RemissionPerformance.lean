import TaxLaw.AmnestyApplications
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def afterAmnestyAssessment (income : Bool) (p : RemissionApplication) :=
  remissionEligibleYear income p && p.boardDeficiency.any (fun d =>
    d.valid && (remissionInterval p).2.stamp < d.stamp) &&
    (p.uponReturnFiledForProgram || (!income && amnestyUnderlyingOmission p && !criminalSnapshotBar false p)) &&
    p.correctTax > p.originalOrAmendedTaxShown
def tenYearSalesDate (p : RemissionApplication) :=
  Procedure.months (Merchants.quarterDue p.requestedPeriod.begins) 120
def performanceRows (src : String) (p : RemissionApplication) : Plan Effect :=
  let income := src == "19733"
  let row := directRow
  let eligible := remissionEligibleYear income p
  let payment := paidAmnesty income p || appliedForPlan p
  let qualified := remissionEnrollment income p
  let approval := approvedAmnestyPlan p
  let violation := approval && p.agreement.any planDefault
  let later := afterAmnestyAssessment income p
  let timely := later && (income || paidByDate (tenYearSalesDate p) p.boardDeficiency)
  let first := [
    row qualified "Statutory application and follow-up requirements met.",
    row eligible "Covered period and tax under the historical amnesty.",
    row (eligible && validRemissionRequest p) "Completed election filed in the period under penalty of perjury.",
    [clause eligible False (.deadline (remediationBy p))]]
  let cure := row (eligible && amnestyReturns p) "Required original and amended returns filed by the follow-up deadline."
  let paid := row (eligible && payment) "Full tax and interest on all requested periods and proposal portions paid or installment agreement requested."
  let returns := if income then [
    row eligible "File completed originals for years with omitted returns.",
    row eligible "Amend for understated years." ++ cure,paid,
    row (eligible && paidAmnesty true p) "Full payment treated as made during the amnesty. Section 19101(c)(3) also applies to an amnesty notice."]
    else [cure,paid,row eligible "Include unpaid taxes and interest on requested proposed determination portions."]
  let bankruptcy := row p.filedTitle11 "Submit a federal bankruptcy court order permitting participation." ++
    row (p.filedTitle11 && !p.bankruptcyCourtOrderSubmitted) "Required bankruptcy order missing."
  let plan := row (eligible && appliedForPlan p) "Board may enter into a plan. Final payment must be due and paid by June 30, 2006." ++
    [clause (eligible && appliedForPlan p && !approval) False (.review "Check whether the board signed a plan on the required terms.")]
  let interest := row p.agreement.isSome (if income then "Include section 19521 interest on the balance." else "Include prescribed interest on the balance.")
  let breached := row (revokesWaiver income p) "Penalty waiver void, including waived fees where applicable." ++
    row (violation && !revokesWaiver income p) "Board excuse preserves waiver."
  let accelerated := row violation "Tax, interest, penalties and applicable fees become immediately due on default."
  let prescribed := row true "Use the prescribed application. Neither payment alone nor a refund offset replaces it."
  let difference := row timely "Assessment, penalties and criminal action concern the difference only. Earlier waivers survive." ++
    [clause timely False (.cents (p.correctTax - p.originalOrAmendedTaxShown))]
  let tail := if income then
    [plan,interest,breached,accelerated,prescribed,
     row true "Streamline applications consistently with collection and enforcement.",
     difference ++ row timely "Fees may also be imposed.",row true "Subdivision (c) revenues are subject to sections 19602 and 19604."]
    else [plan ++ interest ++ breached ++ accelerated,
      difference ++ row timely "Double the otherwise applicable penalty rate." ++
        [clause timely False (.cents (2*p.ordinaryDeficiencyPenaltyCents))],
      [clause later False (.deadline (tenYearSalesDate p)),
       clause (later && !timely) False (.review "Special ten-year determination period elapsed. Check independent rules.")],
      prescribed ++ row true "Cross-period refund offset requires an application."]
  ⟨src,first ++ returns ++ [bankruptcy] ++ tail⟩

structure RemissionPublication where
  implementingChapter : Bool
  writtenNoticePracticable : Bool
  taxpayerMissedOrAmountIncorrect : Bool
  deriving Repr, ToJson, FromJson
def remissionPublicityRows (src : String) (q : RemissionPublication) : Plan Effect :=
  let active := q.implementingChapter
  let row := directRow
  if src == "19735" then
    ⟨src,[row active "FTB may issue forms, instructions, notices, rules and guidance, including application requirements, and take necessary actions.",
      row active "Chapter 3.5 of Government Code Title 2, Division 3, Part 1 does not apply to these implementation measures."]⟩
  else
    ⟨src,[row active "Conduct outreach and adequate publicity including increased and new penalties for nonparticipation.",
      row active "Make reasonable efforts to identify liabilities." ++
      row (active && q.writtenNoticePracticable) "Send written notice of eligibility." ++
      row (active && q.taxpayerMissedOrAmountIncorrect) "Missing or inaccurate notice alone neither precludes participation nor abates the section 19777.5 charge."]⟩
theorem amnesty_notice_and_holiday :
    let q := {amnestyIn2005 true with
      amnestyNoticeMailed := some ⟨2005,6,1⟩, allRequestedTaxesInterestAndProposalPortionsPaid := some ⟨2005,6,16⟩}
    remediationBy q = ⟨2005,5,31⟩ ∧ paidAmnesty true q ∧ !paidAmnesty false q ∧
    !paidAmnesty true {q with allRequestedTaxesInterestAndProposalPortionsPaid := some ⟨2005,6,17⟩} ∧
    tenYearSalesDate q = ⟨2012,4,30⟩ := by decide +kernel
def lateAmnestyPlan : ProgramInstallment := ⟨⟨2005,5,16⟩,⟨2006,6,29⟩,some ⟨2006,6,30⟩,true,true,true,false⟩
theorem different_amnesty_excuses :
    let q := {amnestyIn2005 true with
      installmentApplied := some ⟨2005,5,11⟩, agreement := some lateAmnestyPlan,
      allRequestedTaxesInterestAndProposalPortionsPaid := none}
    revokesWaiver true q ∧ !revokesWaiver false q ∧
      revokesWaiver false {q with agreement := some {lateAmnestyPlan with lastPaid := some ⟨2006,7,1⟩}} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
