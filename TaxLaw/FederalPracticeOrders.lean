import TaxLaw.FranchiseRulemaking
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
structure AppraisalOrder where
  treasury330c : Bool
  penalty6701a : Bool
  declarationNoProbativeEffect : Bool
  barredEvidenceOrTestimony : Bool
  thisAppraiserAtBoardOrFTBAdministrativeProceeding : Bool
  deriving Repr, ToJson, FromJson
def nonprobativeAppraisal (p : AppraisalOrder) :=
  p.treasury330c && p.penalty6701a && p.declarationNoProbativeEffect && p.barredEvidenceOrTestimony &&
    p.thisAppraiserAtBoardOrFTBAdministrativeProceeding
def appraisalOrderRows (src : String) (p : AppraisalOrder) : Plan Effect :=
  ⟨src,[directRow p.treasury330c "Treasury action under 31 USC section 330(c).",
    directRow p.penalty6701a "Section 6701(a) penalty assessed.",
    directRow p.declarationNoProbativeEffect "Treasury or IRS administrative appraisals deemed without probative effect.",
    directRow (nonprobativeAppraisal p) "Federal evidence or testimony bar also imposed. Presume no probative effect before BOE or FTB."]⟩
theorem three_sanctions_for_presumption :
    nonprobativeAppraisal ⟨true,true,true,true,true⟩ ∧ !nonprobativeAppraisal ⟨true,true,true,false,true⟩ :=
  by decide +kernel

inductive PracticePresentation where
  | preparingOrFiling | communicating | representing | otherPresentation | none
  deriving Repr, DecidableEq, ToJson, FromJson
inductive OrderReport where
  | concedesAccuracy | givesReasonsForClearError | neither
  deriving Repr, DecidableEq, ToJson, FromJson
structure PractitionerOrder where
  asOf : Date
  finalTreasurySuspensionOrDisbarment330b : Option Date
  effective : Date
  lastDay : Option Date
  noticeFromFTB : Bool
  opportunityForProceeding : Bool
  clearlyErroneousFederalAction : Bool
  ftbActionImposed : Bool
  activity : PracticePresentation
  matterOfTaxpayerRightsPrivilegesOrLiabilitiesBeforeFTB : Bool
  finalOrderUnderSpecified10_80 : Bool
  writtenNoticeToFTB : Option Date
  content : OrderReport
  deriving Repr, ToJson, FromJson
def orderDay (q : PractitionerOrder) :=
  q.finalTreasurySuspensionOrDisbarment330b.filter (fun d => d.valid && d.stamp ≥ 20050719 &&
    q.asOf.valid && d.stamp ≤ q.asOf.stamp)
def beforeFTB (p : PractitionerOrder) := p.activity != .none && p.matterOfTaxpayerRightsPrivilegesOrLiabilitiesBeforeFTB
def stateDisciplineRequired (p : PractitionerOrder) :=
  (orderDay p).isSome && p.effective.valid && p.effective.stamp ≤ p.asOf.stamp &&
    p.lastDay.all (fun d => d.valid && p.asOf.stamp ≤ d.stamp) &&
    p.noticeFromFTB && p.opportunityForProceeding && !p.clearlyErroneousFederalAction
def disciplineReportDue (p : PractitionerOrder) :=
  if beforeFTB p && p.finalOrderUnderSpecified10_80 then (orderDay p).map (California.Statute.plusDays 45)
  else none
def reportedDiscipline (p : PractitionerOrder) :=
  p.writtenNoticeToFTB.any fun d =>
    d.valid && (orderDay p).any (·.stamp ≤ d.stamp) && (disciplineReportDue p).any (d.stamp ≤ ·.stamp) &&
      d.stamp ≤ p.asOf.stamp
def practitionerPenaltyCents (p : PractitionerOrder) :=
  if (disciplineReportDue p).any (·.stamp < p.asOf.stamp) && !reportedDiscipline p then 500000 else 0
def practitionerOrderRows (src : String) (p : PractitionerOrder) : Plan Effect :=
  let deadline := disciplineReportDue p
  let penalty := practitionerPenaltyCents p
  let row := directRow
  ⟨src,[
    row (stateDisciplineRequired p) "FTB shall suspend or disbar during the federal period." ++
      row ((orderDay p).isSome && !p.clearlyErroneousFederalAction && !(p.noticeFromFTB && p.opportunityForProceeding))
        "Give notice and opportunity for a proceeding before discipline.",
    row true "Apply practice and presentation definitions.",
    row (beforeFTB p) "Practices before FTB in a matter of taxpayer rights, privileges or liabilities.",
    row (p.activity != .none) "Presentation includes filings, communications and client representation.",
    row deadline.isSome "Practitioner must notify FTB in writing within 45 days of the final federal order." ++
      [clause deadline.isSome False (.deadline (deadline.getD p.asOf))],
    row (penalty > 0) "Subject to the failure-to-notify penalty." ++ [clause (penalty > 0) False (.cents penalty)],
    row deadline.isSome "Concede accuracy or give reasons for clear error." ++
      [clause (deadline.isSome && p.writtenNoticeToFTB.isSome && p.content == .neither) False
        (.review "Check whether the defective notice constitutes a failure subject to penalty.")],
    row p.ftbActionImposed "Review may be sought under CCP section 1085.",
    row true "FTB may prescribe implementing regulations.",
    row (orderDay p).isSome "Final federal order issued on or after July 19, 2005."]⟩
def disciplineOrderCase : PractitionerOrder :=
  ⟨⟨2025,4,16⟩,some ⟨2025,3,1⟩,⟨2025,3,1⟩,none,true,true,false,true,
   .communicating,true,true,some ⟨2025,4,15⟩,.givesReasonsForClearError⟩
theorem federal_order_and_reporting_independent :
    let q := disciplineOrderCase
    stateDisciplineRequired q ∧ practitionerPenaltyCents q = 0 ∧
    let p := {q with clearlyErroneousFederalAction := true, writtenNoticeToFTB := none}
    !stateDisciplineRequired p ∧ practitionerPenaltyCents p = 500000 ∧
    practitionerPenaltyCents {p with asOf := ⟨2025,4,15⟩} = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
