import TaxLaw.AssessmentDeadlines
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive DeliveryOfDeterminationsQuestion where
  | ca30206 (facts : IssuedDetermination)
  | ca38416 (facts : IssuedDetermination)
  | ca40076 (facts : IssuedDetermination)
  | ca41075 (facts : IssuedDetermination)
  | ca46202 (facts : IssuedDetermination)
  | ca60311 (facts : IssuedDetermination)
  | ca7671 (facts : IssuedDetermination)
  | ca8781 (facts : IssuedDetermination)
  | ca6486 (facts : IssuedDetermination)
  deriving Repr, ToJson, FromJson

def deliveryOfDeterminationsPlan : DeliveryOfDeterminationsQuestion → Plan Effect
  | .ca30206 x => assessmentNoticeRows "30206" x
  | .ca38416 x => assessmentNoticeRows "38416" x
  | .ca40076 x => assessmentNoticeRows "40076" x
  | .ca41075 x => assessmentNoticeRows "41075" x
  | .ca46202 x => assessmentNoticeRows "46202" x
  | .ca60311 x => assessmentNoticeRows "60311" x
  | .ca7671 x => assessmentNoticeRows "7671" x
  | .ca8781 x => assessmentNoticeRows "8781" x
  | .ca6486 x => assessmentNoticeRows "6486" x

abbrev deliveryOfDeterminationsRule := readPlan deliveryOfDeterminationsPlan
theorem deliveryOfDeterminations_cases (key : String) (x : DeliveryOfDeterminationsQuestion) (v : Judgments Effect) :
    resolve (deliveryOfDeterminationsRule key) x = some v ↔ permits (deliveryOfDeterminationsRule key) x v :=
  prescribed_effect _ _ _

inductive CrossReferenceNoticeQuestion where
  | ca30365 (facts : RequiredService)
  | ca32404 (facts : RequiredService)
  | ca38605 (facts : RequiredService)
  | ca40115 (facts : RequiredService)
  | ca41104 (facts : RequiredService)
  | ca43454 (facts : RequiredService)
  | ca45654 (facts : RequiredService)
  | ca46505 (facts : RequiredService)
  | ca50142 (facts : RequiredService)
  | ca55224 (facts : RequiredService)
  | ca6906 (facts : RequiredService)
  | ca32306 (facts : RequiredService)
  | ca43307 (facts : RequiredService)
  | ca45307 (facts : RequiredService)
  | ca46357 (facts : RequiredService)
  | ca50120 (facts : RequiredService)
  | ca55087 (facts : RequiredService)
  | ca7707 (facts : RequiredService)
  | ca6515 (facts : RequiredService)
  | ca6539 (facts : RequiredService)
  | ca6566 (facts : RequiredService)
  deriving Repr, ToJson, FromJson

def crossReferenceNoticePlan : CrossReferenceNoticeQuestion → Plan Effect
  | .ca30365 x => linkedAssessmentNotice "30365" "30206" true x
  | .ca32404 x => linkedAssessmentNotice "32404" "32271" true x
  | .ca38605 x => linkedAssessmentNotice "38605" "38416" true x
  | .ca40115 x => linkedAssessmentNotice "40115" "40076" true x
  | .ca41104 x => linkedAssessmentNotice "41104" "41075" true x
  | .ca43454 x => linkedAssessmentNotice "43454" "43201" true x
  | .ca45654 x => linkedAssessmentNotice "45654" "45201" true x
  | .ca46505 x => linkedAssessmentNotice "46505" "46202" true x
  | .ca50142 x => linkedAssessmentNotice "50142" "50113" true x
  | .ca55224 x => linkedAssessmentNotice "55224" "55061" true x
  | .ca6906 x => linkedAssessmentNotice "6906" "6486" true x
  | .ca32306 x => linkedAssessmentNotice "32306" "32271" false x
  | .ca43307 x => linkedAssessmentNotice "43307" "43201 or §43201.01" false x
  | .ca45307 x => linkedAssessmentNotice "45307" "43201" false x
  | .ca46357 x => linkedAssessmentNotice "46357" "46202" false x
  | .ca50120 x => linkedAssessmentNotice "50120" "50113" false x
  | .ca55087 x => linkedAssessmentNotice "55087" "55061" false x
  | .ca7707 x => linkedAssessmentNotice "7707" "7671" false x
  | .ca6515 x => linkedAssessmentNotice "6515" "6486" false x
  | .ca6539 x => linkedAssessmentNotice "6539" "6486" false x
  | .ca6566 x => linkedAssessmentNotice "6566" "6486" false x

abbrev crossReferenceNoticeRule := readPlan crossReferenceNoticePlan
theorem crossReferenceNotice_cases (key : String) (x : CrossReferenceNoticeQuestion) (v : Judgments Effect) :
    resolve (crossReferenceNoticeRule key) x = some v ↔ permits (crossReferenceNoticeRule key) x v :=
  prescribed_effect _ _ _

inductive AssessmentAndExtensionQuestion where
  | ca30207 (facts : NoticeLimitation)
  | ca32272 (facts : NoticeLimitation)
  | ca38417 (facts : NoticeLimitation)
  | ca40077 (facts : NoticeLimitation)
  | ca41076 (facts : NoticeLimitation)
  | ca43202 (facts : NoticeLimitation)
  | ca45202 (facts : NoticeLimitation)
  | ca46203 (facts : NoticeLimitation)
  | ca50113x1 (facts : NoticeLimitation)
  | ca55062 (facts : NoticeLimitation)
  | ca60315 (facts : NoticeLimitation)
  | ca7675 (facts : NoticeLimitation)
  | ca8782 (facts : NoticeLimitation)
  | ca6487 (facts : NoticeLimitation)
  | ca30208 (facts : NoticeLimitation)
  | ca32273 (facts : NoticeLimitation)
  | ca38419 (facts : NoticeLimitation)
  | ca40079 (facts : NoticeLimitation)
  | ca41078 (facts : NoticeLimitation)
  | ca43204 (facts : NoticeLimitation)
  | ca45203 (facts : NoticeLimitation)
  | ca46205 (facts : NoticeLimitation)
  | ca50113x2 (facts : NoticeLimitation)
  | ca55064 (facts : NoticeLimitation)
  | ca60317 (facts : NoticeLimitation)
  | ca7676 (facts : NoticeLimitation)
  | ca8783 (facts : NoticeLimitation)
  | ca6488 (facts : NoticeLimitation)
  deriving Repr, ToJson, FromJson

def assessmentAndExtensionPlan : AssessmentAndExtensionQuestion → Plan Effect
  | .ca30207 x => serviceDeadlineRows "30207" "30207" x
  | .ca32272 x => serviceDeadlineRows "32272" "32272" x
  | .ca38417 x => serviceDeadlineRows "38417" "38417" x
  | .ca40077 x => serviceDeadlineRows "40077" "40077" x
  | .ca41076 x => serviceDeadlineRows "41076" "41076" x
  | .ca43202 x => serviceDeadlineRows "43202" "43202" x
  | .ca45202 x => serviceDeadlineRows "45202" "45202" x
  | .ca46203 x => serviceDeadlineRows "46203" "46203" x
  | .ca50113x1 x => serviceDeadlineRows "50113.1" "50113.1" x
  | .ca55062 x => serviceDeadlineRows "55062" "55062" x
  | .ca60315 x => serviceDeadlineRows "60315" "60315" x
  | .ca7675 x => serviceDeadlineRows "7675" "7675" x
  | .ca8782 x => serviceDeadlineRows "8782" "8782" x
  | .ca6487 x => serviceDeadlineRows "6487" "6487" x
  | .ca30208 x => serviceDeadlineRows "30208" "30207" x
  | .ca32273 x => serviceDeadlineRows "32273" "32272" x
  | .ca38419 x => serviceDeadlineRows "38419" "38417" x
  | .ca40079 x => serviceDeadlineRows "40079" "40077" x
  | .ca41078 x => serviceDeadlineRows "41078" "41076" x
  | .ca43204 x => serviceDeadlineRows "43204" "43202" x
  | .ca45203 x => serviceDeadlineRows "45203" "45202" x
  | .ca46205 x => serviceDeadlineRows "46205" "46203" x
  | .ca50113x2 x => serviceDeadlineRows "50113.2" "50113.1" x
  | .ca55064 x => serviceDeadlineRows "55064" "55062" x
  | .ca60317 x => serviceDeadlineRows "60317" "60315" x
  | .ca7676 x => serviceDeadlineRows "7676" "7675" x
  | .ca8783 x => serviceDeadlineRows "8783" "8782" x
  | .ca6488 x => serviceDeadlineRows "6488" "6487" x

abbrev assessmentAndExtensionRule := readPlan assessmentAndExtensionPlan
theorem assessmentAndExtension_cases (key : String) (x : AssessmentAndExtensionQuestion) (v : Judgments Effect) :
    resolve (assessmentAndExtensionRule key) x = some v ↔ permits (assessmentAndExtensionRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
