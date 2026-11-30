import TaxLaw.AuditCommunicationRights
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SafeguardScopeQuestion where
  | ca30458 (facts : Applicability)
  | ca32460 (facts : Applicability)
  | ca40200 (facts : Applicability)
  | ca41160 (facts : Applicability)
  | ca43511 (facts : Applicability)
  | ca45856 (facts : Applicability)
  | ca46611 (facts : Applicability)
  | ca50156 (facts : Applicability)
  | ca55321 (facts : Applicability)
  | ca60621 (facts : Applicability)
  | ca8260 (facts : Applicability)
  | ca9260 (facts : Applicability)
  | ca21003 (facts : Applicability)
  deriving Repr, ToJson, FromJson

def safeguardScopePlan : SafeguardScopeQuestion → Plan Effect
  | .ca30458 x => administrationRows "30458" "The board" x
  | .ca32460 x => administrationRows "32460" "The board" x
  | .ca40200 x => administrationRows "40200" "The board" x
  | .ca41160 x => administrationRows "41160" "The department" x
  | .ca43511 x => administrationRows "43511" "The board" x
  | .ca45856 x => administrationRows "45856" "The board" x
  | .ca46611 x => administrationRows "46611" "The board" x
  | .ca50156 x => administrationRows "50156" "The board" x
  | .ca55321 x => administrationRows "55321" "The board" x
  | .ca60621 x => administrationRows "60621" "The board" x
  | .ca8260 x => administrationRows "8260" "The board" x
  | .ca9260 x => administrationRows "9260" "The board" x
  | .ca21003 x => franchiseScopeRows "21003" x

abbrev safeguardScopeRule := readPlan safeguardScopePlan
theorem safeguardScope_cases (key : String) (x : SafeguardScopeQuestion) (v : Judgments Effect) :
    resolve (safeguardScopeRule key) x = some v ↔ permits (safeguardScopeRule key) x v :=
  prescribed_effect _ _ _

inductive SafeguardStayQuestion where
  | ca30458x1 (facts : TaxStay)
  | ca32461 (facts : TaxStay)
  | ca40201 (facts : TaxStay)
  | ca43512 (facts : TaxStay)
  | ca45857 (facts : TaxStay)
  | ca46612 (facts : TaxStay)
  | ca50156x1 (facts : TaxStay)
  | ca55322 (facts : TaxStay)
  | ca60622 (facts : TaxStay)
  | ca8261 (facts : TaxStay)
  | ca9261 (facts : TaxStay)
  | ca41161 (facts : TaxStay)
  deriving Repr, ToJson, FromJson

def safeguardStayPlan : SafeguardStayQuestion → Plan Effect
  | .ca30458x1 x => advocateRows "30458.1" "executive officer of the board" x
  | .ca32461 x => advocateRows "32461" "executive officer of the board" x
  | .ca40201 x => advocateRows "40201" "executive officer of the board" x
  | .ca43512 x => advocateRows "43512" "executive officer of the board" x
  | .ca45857 x => advocateRows "45857" "executive officer of the board" x
  | .ca46612 x => advocateRows "46612" "executive officer of the board" x
  | .ca50156x1 x => advocateRows "50156.1" "executive officer of the board" x
  | .ca55322 x => advocateRows "55322" "executive officer of the board" x
  | .ca60622 x => advocateRows "60622" "executive officer of the board" x
  | .ca8261 x => advocateRows "8261" "executive officer of the board" x
  | .ca9261 x => advocateRows "9261" "executive officer of the board" x
  | .ca41161 x => advocateRows "41161" "director of the department" x

abbrev safeguardStayRule := readPlan safeguardStayPlan
theorem safeguardStay_cases (key : String) (x : SafeguardStayQuestion) (v : Judgments Effect) :
    resolve (safeguardStayRule key) x = some v ↔ permits (safeguardStayRule key) x v :=
  prescribed_effect _ _ _

inductive PayerHearingQuestion where
  | ca30458x3 (facts : List Hearing)
  | ca32463 (facts : List Hearing)
  | ca40203 (facts : List Hearing)
  | ca41163 (facts : List Hearing)
  | ca43514 (facts : List Hearing)
  | ca45859 (facts : List Hearing)
  | ca46614 (facts : List Hearing)
  | ca50156x3 (facts : List Hearing)
  | ca55324 (facts : List Hearing)
  | ca60624 (facts : List Hearing)
  | ca8263 (facts : List Hearing)
  | ca9263 (facts : List Hearing)
  deriving Repr, ToJson, FromJson

def payerHearingPlan : PayerHearingQuestion → Plan Effect
  | .ca30458x3 x => hearingRows "30458.3" 2 true x
  | .ca32463 x => hearingRows "32463" 1 true x
  | .ca40203 x => hearingRows "40203" 1 true x
  | .ca41163 x => hearingRows "41163" 1 false x
  | .ca43514 x => hearingRows "43514" 1 true x
  | .ca45859 x => hearingRows "45859" 1 true x
  | .ca46614 x => hearingRows "46614" 1 true x
  | .ca50156x3 x => hearingRows "50156.3" 1 true x
  | .ca55324 x => hearingRows "55324" 1 true x
  | .ca60624 x => hearingRows "60624" 1 true x
  | .ca8263 x => hearingRows "8263" 1 true x
  | .ca9263 x => hearingRows "9263" 1 true x

abbrev payerHearingRule := readPlan payerHearingPlan
theorem payerHearing_cases (key : String) (x : PayerHearingQuestion) (v : Judgments Effect) :
    resolve (payerHearingRule key) x = some v ↔ permits (payerHearingRule key) x v :=
  prescribed_effect _ _ _

inductive StaffRevenueGoalsQuestion where
  | ca30458x5 (facts : StaffMetric)
  | ca32465 (facts : StaffMetric)
  | ca40205 (facts : StaffMetric)
  | ca43516 (facts : StaffMetric)
  | ca45861 (facts : StaffMetric)
  | ca50156x5 (facts : StaffMetric)
  | ca60626 (facts : StaffMetric)
  | ca8265 (facts : StaffMetric)
  | ca9265 (facts : StaffMetric)
  | ca41165 (facts : StaffMetric)
  | ca46616 (facts : StaffMetric)
  | ca55326 (facts : StaffMetric)
  | ca21008 (facts : StaffMetric)
  deriving Repr, ToJson, FromJson

def staffRevenueGoalsPlan : StaffRevenueGoalsQuestion → Plan Effect
  | .ca30458x5 x => quotas "30458.5" "the Government Code §15616 report" true x
  | .ca32465 x => quotas "32465" "the Government Code §15616 report" true x
  | .ca40205 x => quotas "40205" "the Government Code §15616 report" true x
  | .ca43516 x => quotas "43516" "the Government Code §15616 report" true x
  | .ca45861 x => quotas "45861" "the Government Code §15616 report" true x
  | .ca50156x5 x => quotas "50156.5" "the Government Code §15616 report" true x
  | .ca60626 x => quotas "60626" "the Government Code §15616 report" true x
  | .ca8265 x => quotas "8265" "the Government Code §15616 report" true x
  | .ca9265 x => quotas "9265" "the Government Code §15616 report" true x
  | .ca41165 x => quotas "41165" "the Government Code §15616 report" true x
  | .ca46616 x => quotas "46616" "the Government Code §15616 report" false x
  | .ca55326 x => quotas "55326" "the Government Code §15616 report" false x
  | .ca21008 x => quotas "21008" "a letter to the Legislature" false x

abbrev staffRevenueGoalsRule := readPlan staffRevenueGoalsPlan
theorem staffRevenueGoals_cases (key : String) (x : StaffRevenueGoalsQuestion) (v : Judgments Effect) :
    resolve (staffRevenueGoalsRule key) x = some v ↔ permits (staffRevenueGoalsRule key) x v :=
  prescribed_effect _ _ _

inductive StaffContactQuestion where
  | ca30458x6 (facts : ContactProgram)
  | ca32466 (facts : ContactProgram)
  | ca40206 (facts : ContactProgram)
  | ca43517 (facts : ContactProgram)
  | ca45862 (facts : ContactProgram)
  | ca46617 (facts : ContactProgram)
  | ca50156x6 (facts : ContactProgram)
  | ca55327 (facts : ContactProgram)
  | ca60627 (facts : ContactProgram)
  | ca8266 (facts : ContactProgram)
  | ca9266 (facts : ContactProgram)
  | ca41166 (facts : ContactProgram)
  | ca21009 (facts : ContactProgram)
  deriving Repr, ToJson, FromJson

def staffContactPlan : StaffContactQuestion → Plan Effect
  | .ca30458x6 x => contactRows "30458.6" false x
  | .ca32466 x => contactRows "32466" false x
  | .ca40206 x => contactRows "40206" false x
  | .ca43517 x => contactRows "43517" false x
  | .ca45862 x => contactRows "45862" false x
  | .ca46617 x => contactRows "46617" false x
  | .ca50156x6 x => contactRows "50156.6" false x
  | .ca55327 x => contactRows "55327" false x
  | .ca60627 x => contactRows "60627" false x
  | .ca8266 x => contactRows "8266" false x
  | .ca9266 x => contactRows "9266" false x
  | .ca41166 x => contactRows "41166" false x
  | .ca21009 x => contactRows "21009" true x

abbrev staffContactRule := readPlan staffContactPlan
theorem staffContact_cases (key : String) (x : StaffContactQuestion) (v : Judgments Effect) :
    resolve (staffContactRule key) x = some v ↔ permits (staffContactRule key) x v :=
  prescribed_effect _ _ _

inductive OverdueReviewsQuestion where
  | ca30458x7 (facts : PendingCase)
  | ca32467 (facts : PendingCase)
  | ca60628 (facts : PendingCase)
  | ca8267 (facts : PendingCase)
  | ca40207 (facts : PendingCase)
  | ca41167 (facts : PendingCase)
  | ca55328 (facts : PendingCase)
  | ca9267 (facts : PendingCase)
  | ca43518 (facts : PendingCase)
  | ca45863 (facts : PendingCase)
  | ca46618 (facts : PendingCase)
  | ca50156x7 (facts : PendingCase)
  | ca21010 (facts : PendingCase)
  deriving Repr, ToJson, FromJson

def overdueReviewsPlan : OverdueReviewsQuestion → Plan Effect
  | .ca30458x7 x => promptRows "30458.7" "" false x
  | .ca32467 x => promptRows "32467" "" false x
  | .ca60628 x => promptRows "60628" "" false x
  | .ca8267 x => promptRows "8267" "" false x
  | .ca40207 x => promptRows "40207" "" false x
  | .ca41167 x => promptRows "41167" "" false x
  | .ca55328 x => promptRows "55328" "" false x
  | .ca9267 x => promptRows "9267" "" false x
  | .ca43518 x => promptRows "43518" "Toxic Substances Control Department of California EPA, " false x
  | .ca45863 x => promptRows "45863" "Department of Resources Recycling and Recovery, " false x
  | .ca46618 x => promptRows "46618" "Department of Fish and Game, " false x
  | .ca50156x7 x => promptRows "50156.7" "State Water Resources Control Board, " false x
  | .ca21010 x => promptRows "21010" "State Board of Equalization, State Bar and California Society of Certified Public Accountants, " true x

abbrev overdueReviewsRule := readPlan overdueReviewsPlan
theorem overdueReviews_cases (key : String) (x : OverdueReviewsQuestion) (v : Judgments Effect) :
    resolve (overdueReviewsRule key) x = some v ↔ permits (overdueReviewsRule key) x v :=
  prescribed_effect _ _ _

inductive ConferenceRightsQuestion where
  | ca30458x8 (facts : Interview)
  | ca32468 (facts : Interview)
  | ca43519 (facts : Interview)
  | ca45864 (facts : Interview)
  | ca46619 (facts : Interview)
  | ca50156x8 (facts : Interview)
  | ca55329 (facts : Interview)
  | ca60629 (facts : Interview)
  | ca8268 (facts : Interview)
  | ca9268 (facts : Interview)
  | ca41168 (facts : Interview)
  | ca21011 (facts : Interview)
  deriving Repr, ToJson, FromJson

def conferenceRightsPlan : ConferenceRightsQuestion → Plan Effect
  | .ca30458x8 x => meetingRows "30458.8" false x
  | .ca32468 x => meetingRows "32468" false x
  | .ca43519 x => meetingRows "43519" false x
  | .ca45864 x => meetingRows "45864" false x
  | .ca46619 x => meetingRows "46619" false x
  | .ca50156x8 x => meetingRows "50156.8" false x
  | .ca55329 x => meetingRows "55329" false x
  | .ca60629 x => meetingRows "60629" false x
  | .ca8268 x => meetingRows "8268" false x
  | .ca9268 x => meetingRows "9268" false x
  | .ca41168 x => meetingRows "41168" false x
  | .ca21011 x => meetingRows "21011" true x

abbrev conferenceRightsRule := readPlan conferenceRightsPlan
theorem conferenceRights_cases (key : String) (x : ConferenceRightsQuestion) (v : Judgments Effect) :
    resolve (conferenceRightsRule key) x = some v ↔ permits (conferenceRightsRule key) x v :=
  prescribed_effect _ _ _

inductive PayerCommunicationsQuestion where
  | ca30458x4 (facts : Message)
  | ca32464 (facts : Message)
  | ca40204 (facts : Message)
  | ca60625 (facts : Message)
  | ca8264 (facts : Message)
  | ca9264 (facts : Message)
  | ca43515 (facts : Message)
  | ca55325 (facts : Message)
  | ca45860 (facts : Message)
  | ca50156x4 (facts : Message)
  | ca41164 (facts : Message)
  | ca46615 (facts : Message)
  | ca21007 (facts : Message)
  deriving Repr, ToJson, FromJson

def payerCommunicationsPlan : PayerCommunicationsQuestion → Plan Effect
  | .ca30458x4 x => noticeRows "30458.4" false x
  | .ca32464 x => noticeRows "32464" false x
  | .ca40204 x => noticeRows "40204" false x
  | .ca60625 x => noticeRows "60625" false x
  | .ca8264 x => noticeRows "8264" false x
  | .ca9264 x => noticeRows "9264" false x
  | .ca43515 x => noticeRows "43515" false x
  | .ca55325 x => noticeRows "55325" false x
  | .ca45860 x => noticeRows "45860" false x
  | .ca50156x4 x => noticeRows "50156.4" false x
  | .ca41164 x => noticeRows "41164" false x
  | .ca46615 x => noticeRows "46615" false x
  | .ca21007 x => noticeRows "21007" true x

abbrev payerCommunicationsRule := readPlan payerCommunicationsPlan
theorem payerCommunications_cases (key : String) (x : PayerCommunicationsQuestion) (v : Judgments Effect) :
    resolve (payerCommunicationsRule key) x = some v ↔ permits (payerCommunicationsRule key) x v :=
  prescribed_effect _ _ _

inductive TaxEducationQuestion where
  | ca30458x2 (facts : Education)
  | ca32462 (facts : Education)
  | ca60623 (facts : Education)
  | ca8262 (facts : Education)
  | ca9262 (facts : Education)
  | ca43513 (facts : Education)
  | ca55323 (facts : Education)
  | ca45858 (facts : Education)
  | ca46613 (facts : Education)
  | ca40202 (facts : Education)
  | ca41162 (facts : Education)
  | ca50156x2 (facts : Education)
  | ca21005 (facts : Education)
  deriving Repr, ToJson, FromJson

def taxEducationPlan : TaxEducationQuestion → Plan Effect
  | .ca30458x2 x => educationSteps "30458.2" false true x
  | .ca32462 x => educationSteps "32462" false true x
  | .ca60623 x => educationSteps "60623" false true x
  | .ca8262 x => educationSteps "8262" false true x
  | .ca9262 x => educationSteps "9262" false true x
  | .ca43513 x => educationSteps "43513" false true x
  | .ca55323 x => educationSteps "55323" false true x
  | .ca45858 x => educationSteps "45858" false true x
  | .ca46613 x => educationSteps "46613" false true x
  | .ca40202 x => educationSteps "40202" false true x
  | .ca41162 x => educationSteps "41162" false false x
  | .ca50156x2 x => educationSteps "50156.2" false true x
  | .ca21005 x => educationSteps "21005" true false x

abbrev taxEducationRule := readPlan taxEducationPlan
theorem taxEducation_cases (key : String) (x : TaxEducationQuestion) (v : Judgments Effect) :
    resolve (taxEducationRule key) x = some v ↔ permits (taxEducationRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
