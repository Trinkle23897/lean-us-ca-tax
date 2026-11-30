import TaxLaw.ManufacturedHomeAdministration
import TaxLaw.PropertyAdvice

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw

structure AssessmentAdvocacy where
  uniformPracticeFeasible : Bool
  duplicativeFormReview : Bool
  writtenComplaintOrInquiry : Bool
  adequateProofAndAllRequiredFilings : Bool
  timelyAssessmentAppeal : Bool
  chargesFromAssessorFailureToRequestDataOrMethod : Bool
  chargesFromGoodFaithRelianceOnWrittenAdvice : Bool
  errorInAssessment : Bool
  deriving Repr, ToJson, FromJson
def assessorAdvocacyRows (src : String) (p : AssessmentAdvocacy) : Plan RegionalEffect :=
  let row := regionalRow
  let all := row true
  let forms := row (!p.duplicativeFormReview)
  match src with
  | "5901" => ⟨src,[all "Legislative findings.",
      all "Misunderstandings often cause taxpayer disputes.",
      all "Information and understanding improve taxpayer relations.",
      all "Proper assessment and collection are essential to local government and public welfare.",
      row p.uniformPracticeFeasible "Advance uniform appraisal and assessment as feasible."]⟩
  | "5904" => ⟨src,[all "Board designates Property Taxpayers' Advocate to review procedure adequacy.",
      all "Review assessment information distribution among Board, assessors and taxpayers.",
      all "Review prompt resolution of inquiries, complaints and problems.",
      all "Designated by and reporting directly to executive officer. Report on procedures and revisions at least annually.",
      all "No compulsory reassignment within Board."]⟩
  | "5905" => ⟨src,[all "Advocate periodically reviews and reports on adequacy and needed procedures.",
      all "Education for Board, assessors and staff, local equalization and appeal boards and taxpayers.",
      all "Review development and availability of simple nontechnical written materials covering all listed topics.",
      all "California real and personal property tax.",all "Exemptions.",all "Supplemental assessments.",
      all "Escape assessments.",all "Assessment procedures.",all "Taxpayer duties, responsibilities and rights.",
      all "Board, assessor and other property tax authority duties, responsibilities and rights.",all "Appeal procedures."]⟩
  | "5906" => ⟨src,[forms "Periodically review Board statements and forms to extent nonduplicative.",
      forms "Evaluate effect of forms and instructions on compliance.",forms "Evaluate necessity and relevance.",
      all "Review complaints and identify recurrent conflicts, including the following matters.",
      row p.writtenComplaintOrInquiry "Review adequacy and timeliness of response.",
      row p.adequateProofAndAllRequiredFilings "Review adequacy and timeliness of roll corrections, cancellation or refund.",
      row p.timelyAssessmentAppeal "Review timeliness, fairness and accessibility of hearings and decisions.",
      row (p.chargesFromAssessorFailureToRequestDataOrMethod || p.chargesFromGoodFaithRelianceOnWrittenAdvice)
        "Review resulting penalties and interest.",
      all "Existing requirements and limits on correction, cancellation, refunds and charges continue to govern.",
      all "Board holds annual public hearing on advocate report and remedies, soliciting assessors, local agencies and taxpayers."]⟩
  | _ => ⟨src,[all "Legislative intent.",
      all "Fair and understandable explanation of rights and duties, prompt response to legitimate questions and appeals." ++
        row p.errorInAssessment "Promptly correct assessment error.",
      all "Independent nonduplicative advocate reviews from taxpayer perspective and reports and recommends changes to executive officer."]⟩
def appraisalInquiry : AssessmentAdvocacy := ⟨true,false,true,true,true,false,true,true⟩
def propertyAdviceRows (src : String) (p : SpecialAssets.Request) : Plan RegionalEffect :=
  let row := regionalRow
  let result := SpecialAssets.relief p
  ⟨src,[row p.specificRequestWritten "Assessor may respond and first consult Board staff. Explain current county interpretation and limited binding effect.",
    row result.eligibleForChargeRelief "Remove penalties and interest attributable to reasonable reliance. Amount abated and balance due follow." ++
      regionalAmount true result.abated ++ regionalAmount true result.owed,
    row (p.specificRequestWritten && p.allMaterialFacts) "Written request fully discloses relevant facts of specified transaction or property.",
    row p.writtenSpecificReply "Assessor specifically states consequences in writing."]⟩
theorem assessment_advice_preserves_principal (p : SpecialAssets.Request) :
    p.lateTax + p.unrelatedCharges ≤ (SpecialAssets.relief p).owed ∧
    (¬p.allMaterialFacts → (SpecialAssets.relief p).abated = 0) := by
  refine ⟨(SpecialAssets.principal_safe p).1,?_⟩
  intro h
  apply SpecialAssets.incomplete_facts
  cases b : p.allMaterialFacts <;> simp_all
end TaxLaw.StateProcedureLaw
