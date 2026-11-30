import TaxLaw.AgencyInquiryScope
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive FranchiseRightsActQuestion where
  | ca21001 (facts : Unit)
  | ca21002 (facts : RightsContext)
  | ca21003x1 (facts : Nat × Bool)
  | ca21003x5 (facts : Bool × Bool)
  | ca21006 (facts : AnnualPackage)
  deriving Repr, ToJson, FromJson

def franchiseRightsActPlan : FranchiseRightsActQuestion → Plan Effect
  | .ca21001 x => actName "21001" x
  | .ca21002 x => purposeRows "21002" x
  | .ca21003x1 x => applicableTitle "21003.1" x
  | .ca21003x5 x => employeeReference "21003.5" x
  | .ca21006 x => annualPackageRows "21006" x

abbrev franchiseRightsActRule := readPlan franchiseRightsActPlan
theorem franchiseRightsAct_cases (key : String) (x : FranchiseRightsActQuestion) (v : Judgments Effect) :
    resolve (franchiseRightsActRule key) x = some v ↔ permits (franchiseRightsActRule key) x v :=
  prescribed_effect _ _ _

inductive FranchiseAdvocateQuestion where
  | ca21004 (facts : AdvocateReview)
  deriving Repr, ToJson, FromJson

def franchiseAdvocatePlan : FranchiseAdvocateQuestion → Plan Effect
  | .ca21004 x => franchiseAdvocateRows "21004" x

abbrev franchiseAdvocateRule := readPlan franchiseAdvocatePlan
theorem franchiseAdvocate_cases (key : String) (x : FranchiseAdvocateQuestion) (v : Judgments Effect) :
    resolve (franchiseAdvocateRule key) x = some v ↔ permits (franchiseAdvocateRule key) x v :=
  prescribed_effect _ _ _

inductive FranchiseCollectionRightsQuestion where
  | ca21015 (facts : WaiverCandidate)
  | ca21023 (facts : SeparatedFilers)
  | ca21024 (facts : DataDispute)
  | ca21025 (facts : California.Date × Bool)
  | ca21026 (facts : DelinquencyMail)
  | ca21027 (facts : PrivateDelivery)
  deriving Repr, ToJson, FromJson

def franchiseCollectionRightsPlan : FranchiseCollectionRightsQuestion → Plan Effect
  | .ca21015 x => limitedWaiver "21015" x
  | .ca21023 x => jointCollectionRows "21023" x
  | .ca21024 x => evidenceRows "21024" x
  | .ca21025 x => matchPayment "21025" x
  | .ca21026 x => annualNoticeRows "21026" x
  | .ca21027 x => privateDeliveryRows "21027" x

abbrev franchiseCollectionRightsRule := readPlan franchiseCollectionRightsPlan
theorem franchiseCollectionRights_cases (key : String) (x : FranchiseCollectionRightsQuestion) (v : Judgments Effect) :
    resolve (franchiseCollectionRightsRule key) x = some v ↔ permits (franchiseCollectionRightsRule key) x v :=
  prescribed_effect _ _ _

inductive AgencyDisciplineQuestion where
  | ca30459 (facts : Inquiry)
  | ca32470 (facts : Inquiry)
  | ca40210 (facts : Inquiry)
  | ca41170 (facts : Inquiry)
  | ca43521 (facts : Inquiry)
  | ca45866 (facts : Inquiry)
  | ca50156x10 (facts : Inquiry)
  | ca55331 (facts : Inquiry)
  | ca8270 (facts : Inquiry)
  | ca60631 (facts : Inquiry)
  | ca46621 (facts : Inquiry)
  | ca9270 (facts : Inquiry)
  | ca21014 (facts : Inquiry)
  deriving Repr, ToJson, FromJson

def agencyDisciplinePlan : AgencyDisciplineQuestion → Plan Effect
  | .ca30459 x => disciplineRows "30459" false false ["cigarette and tobacco products tax"] x
  | .ca32470 x => disciplineRows "32470" false false ["alcoholic beverage tax"] x
  | .ca40210 x => disciplineRows "40210" false false ["energy resources surcharge"] x
  | .ca41170 x => disciplineRows "41170" false false ["emergency telephone users surcharge"] x
  | .ca43521 x => disciplineRows "43521" false false ["hazardous substances tax"] x
  | .ca45866 x => disciplineRows "45866" false false ["integrated waste management fee"] x
  | .ca50156x10 x => disciplineRows "50156.10" false false ["underground storage tank fee"] x
  | .ca55331 x => disciplineRows "55331" false false ["hazardous substances tax"] x
  | .ca8270 x => disciplineRows "8270" false false ["motor vehicle fuel tax"] x
  | .ca60631 x => disciplineRows "60631" false false ["diesel fuel tax"] x
  | .ca46621 x => disciplineRows "46621" false true ["underground storage tank fee"] x
  | .ca9270 x => disciplineRows "9270" false false ["use fuel tax"] x
  | .ca21014 x => disciplineRows "21014" true false ["income tax", "franchise tax"] x

abbrev agencyDisciplineRule := readPlan agencyDisciplinePlan
theorem agencyDiscipline_cases (key : String) (x : AgencyDisciplineQuestion) (v : Judgments Effect) :
    resolve (agencyDisciplineRule key) x = some v ↔ permits (agencyDisciplineRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
