import TaxLaw.JeopardyHearing
import TaxLaw.WeeklyFuelObligations
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive UrgentCollectionAssessmentQuestion where
  | ca30242 (facts : JeopardyBill)
  | ca30241 (facts : JeopardyBill)
  | ca32311 (facts : JeopardyBill)
  | ca38432 (facts : JeopardyBill)
  | ca38431 (facts : JeopardyBill)
  | ca43350 (facts : JeopardyBill)
  | ca45351 (facts : JeopardyBill)
  | ca46301 (facts : JeopardyBill)
  | ca50120x1 (facts : JeopardyBill)
  | ca55101 (facts : JeopardyBill)
  | ca60331 (facts : JeopardyBill)
  | ca60330 (facts : JeopardyBill)
  | ca7699 (facts : JeopardyBill)
  | ca7698 (facts : JeopardyBill)
  | ca8827 (facts : JeopardyBill)
  | ca8826 (facts : JeopardyBill)
  | ca6537 (facts : JeopardyBill)
  | ca6536 (facts : JeopardyBill)
  | ca30174 (facts : JeopardyBill)
  deriving Repr, ToJson, FromJson

def urgentCollectionAssessmentPlan : UrgentCollectionAssessmentQuestion → Plan Effect
  | .ca30242 x => acceleratedPaymentRows "30242" "30201" x
  | .ca30241 x => acceleratedAssessmentRows "30241" "30201" x
  | .ca32311 x => acceleratedAssessmentRows "32311" "32271" x
  | .ca38432 x => acceleratedPaymentRows "38432" "38411" x
  | .ca38431 x => acceleratedAssessmentRows "38431" "38411" x
  | .ca43350 x => acceleratedAssessmentRows "43350" "43201" x
  | .ca45351 x => acceleratedAssessmentRows "45351" "45201" x
  | .ca46301 x => acceleratedAssessmentRows "46301" "46201" x
  | .ca50120x1 x => acceleratedAssessmentRows "50120.1" "50113" x
  | .ca55101 x => acceleratedAssessmentRows "55101" "55061" x
  | .ca60331 x => acceleratedPaymentRows "60331" "60310" x
  | .ca60330 x => acceleratedAssessmentRows "60330" "60310" x
  | .ca7699 x => acceleratedPaymentRows "7699" "7670" x
  | .ca7698 x => acceleratedAssessmentRows "7698" "7670" x
  | .ca8827 x => acceleratedPaymentRows "8827" "8776" x
  | .ca8826 x => acceleratedAssessmentRows "8826" "8776" x
  | .ca6537 x => acceleratedPaymentRows "6537" "6481" x
  | .ca6536 x => acceleratedAssessmentRows "6536" "6481" x
  | .ca30174 x => acceleratedPaymentRows "30174" "30201" x

abbrev urgentCollectionAssessmentRule := readPlan urgentCollectionAssessmentPlan
theorem urgentCollectionAssessment_cases (key : String) (x : UrgentCollectionAssessmentQuestion) (v : Judgments Effect) :
    resolve (urgentCollectionAssessmentRule key) x = some v ↔ permits (urgentCollectionAssessmentRule key) x v :=
  prescribed_effect _ _ _

inductive UrgentPetitionQuestion where
  | ca30243 (facts : UrgentContest)
  | ca32312 (facts : UrgentContest)
  | ca38433 (facts : UrgentContest)
  | ca43351 (facts : UrgentContest)
  | ca45352 (facts : UrgentContest)
  | ca46302 (facts : UrgentContest)
  | ca50120x2 (facts : UrgentContest)
  | ca55102 (facts : UrgentContest)
  | ca60332 (facts : UrgentContest)
  | ca7700 (facts : UrgentContest)
  | ca8828 (facts : UrgentContest)
  | ca6538 (facts : UrgentContest)
  | ca30175 (facts : UrgentContest)
  deriving Repr, ToJson, FromJson

def urgentPetitionPlan : UrgentPetitionQuestion → Plan Effect
  | .ca30243 x => shortPetitionRows "30243" "30201" "Article 5" x
  | .ca32312 x => shortPetitionRows "32312" "32271" "Article 4" x
  | .ca38433 x => shortPetitionRows "38433" "38411" "Article 5" x
  | .ca43351 x => shortPetitionRows "43351" "43201" "Article 4 (commencing with Section 43301)" x
  | .ca45352 x => shortPetitionRows "45352" "45201" "Article 3 (commencing with Section 45301)" x
  | .ca46302 x => shortPetitionRows "46302" "46201" "Article 5 (commencing with Section 46351)" x
  | .ca50120x2 x => shortPetitionRows "50120.2" "50113" "Article 3 (commencing with Section 50114)" x
  | .ca55102 x => shortPetitionRows "55102" "55061" "Article 3 (commencing with Section 55081)" x
  | .ca60332 x => shortPetitionRows "60332" "60310" "Article 5 (commencing with Section 60350)" x
  | .ca7700 x => shortPetitionRows "7700" "7670" "Article 6 (commencing with Section 7710)" x
  | .ca8828 x => shortPetitionRows "8828" "8776" "Article 5" x
  | .ca6538 x => shortPetitionRows "6538" "6481" "Article 5" x
  | .ca30175 x => shortPetitionRows "30175" "30201" "Article 5 (commencing with Section 30241) of Chapter 4" x

abbrev urgentPetitionRule := readPlan urgentPetitionPlan
theorem urgentPetition_cases (key : String) (x : UrgentPetitionQuestion) (v : Judgments Effect) :
    resolve (urgentPetitionRule key) x = some v ↔ permits (urgentPetitionRule key) x v :=
  prescribed_effect _ _ _

inductive UrgentHearingQuestion where
  | ca30243x5 (facts : UrgentHearing)
  | ca32313 (facts : UrgentHearing)
  | ca38435 (facts : UrgentHearing)
  | ca43352 (facts : UrgentHearing)
  | ca45353 (facts : UrgentHearing)
  | ca46303 (facts : UrgentHearing)
  | ca50120x3 (facts : UrgentHearing)
  | ca55103 (facts : UrgentHearing)
  | ca60333 (facts : UrgentHearing)
  | ca7700x5 (facts : UrgentHearing)
  | ca8828x5 (facts : UrgentHearing)
  | ca6538x5 (facts : UrgentHearing)
  deriving Repr, ToJson, FromJson

def urgentHearingPlan : UrgentHearingQuestion → Plan Effect
  | .ca30243x5 x => urgentHearingRows "30243.5" "30201" "30242" "30243" x
  | .ca32313 x => urgentHearingRows "32313" "32271" "32311" "32312" x
  | .ca38435 x => urgentHearingRows "38435" "38411" "38432" "38433" x
  | .ca43352 x => urgentHearingRows "43352" "43201" "43350" "43351" x
  | .ca45353 x => urgentHearingRows "45353" "45201" "45351" "45352" x
  | .ca46303 x => urgentHearingRows "46303" "46201" "46301" "46302" x
  | .ca50120x3 x => urgentHearingRows "50120.3" "50113" "50120.1" "50120.2" x
  | .ca55103 x => urgentHearingRows "55103" "55061" "55101" "55102" x
  | .ca60333 x => urgentHearingRows "60333" "60310" "60331" "60332" x
  | .ca7700x5 x => urgentHearingRows "7700.5" "7670" "7699" "7700" x
  | .ca8828x5 x => urgentHearingRows "8828.5" "8776" "8827" "8828" x
  | .ca6538x5 x => urgentHearingRows "6538.5" "6481" "6537" "6538" x

abbrev urgentHearingRule := readPlan urgentHearingPlan
theorem urgentHearing_cases (key : String) (x : UrgentHearingQuestion) (v : Judgments Effect) :
    resolve (urgentHearingRule key) x = some v ↔ permits (urgentHearingRule key) x v :=
  prescribed_effect _ _ _

inductive WeeklyFuelQuestion where
  | ca60334 (facts : FuelWeek)
  | ca60335 (facts : FuelWeek)
  | ca60336 (facts : FuelWeek)
  | ca60337 (facts : FuelWeek)
  | ca60338 (facts : FuelWeek)
  | ca60339 (facts : JeopardyBill)
  | ca7701 (facts : FuelWeek)
  | ca7702 (facts : FuelWeek)
  | ca7703 (facts : FuelWeek)
  | ca7704 (facts : FuelWeek)
  | ca7705 (facts : FuelWeek)
  | ca7706 (facts : JeopardyBill)
  deriving Repr, ToJson, FromJson

def weeklyFuelPlan : WeeklyFuelQuestion → Plan Effect
  | .ca60334 x => weeklyDutyRows "60334" true x
  | .ca60335 x => weeklyDutyRows "60335" true x
  | .ca60336 x => weeklyDutyRows "60336" true x
  | .ca60337 x => weeklyDutyRows "60337" true x
  | .ca60338 x => weeklyDutyRows "60338" true x
  | .ca60339 x => fuelJeopardyInterestRows "60339" true x
  | .ca7701 x => weeklyDutyRows "7701" false x
  | .ca7702 x => weeklyDutyRows "7702" false x
  | .ca7703 x => weeklyDutyRows "7703" false x
  | .ca7704 x => weeklyDutyRows "7704" false x
  | .ca7705 x => weeklyDutyRows "7705" false x
  | .ca7706 x => fuelJeopardyInterestRows "7706" false x

abbrev weeklyFuelRule := readPlan weeklyFuelPlan
theorem weeklyFuel_cases (key : String) (x : WeeklyFuelQuestion) (v : Judgments Effect) :
    resolve (weeklyFuelRule key) x = some v ↔ permits (weeklyFuelRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
