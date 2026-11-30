import TaxLaw.ReviewOfCountyJudgments
import TaxLaw.CountyAircraftAndHorses
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PublicParcelTransfersQuestion where
  | ca5081 (facts : ExemptTaking)
  | ca5082x1 (facts : ExemptTaking)
  | ca5082 (facts : ExemptTaking)
  | ca5084 (facts : ExemptTaking)
  | ca5086 (facts : ExemptTaking)
  | ca5086x2 (facts : ExemptTaking)
  | ca5090 (facts : ExemptTaking)
  | ca5091 (facts : ExemptTaking)
  | ca5096x7 (facts : ExemptTaking)
  deriving Repr, ToJson, FromJson

def publicParcelTransfersPlan : PublicParcelTransfersQuestion → Plan RegionalEffect
  | .ca5081 x => publicTakingRows "5081" x
  | .ca5082x1 x => publicTakingRows "5082.1" x
  | .ca5082 x => publicTakingRows "5082" x
  | .ca5084 x => publicTakingRows "5084" x
  | .ca5086 x => publicTakingRows "5086" x
  | .ca5086x2 x => publicTakingRows "5086.2" x
  | .ca5090 x => publicTakingRows "5090" x
  | .ca5091 x => publicTakingRows "5091" x
  | .ca5096x7 x => publicTakingRows "5096.7" x

abbrev publicParcelTransfersRule := readPlan publicParcelTransfersPlan
theorem publicParcelTransfers_cases (key : String) (x : PublicParcelTransfersQuestion) (v : Judgments RegionalEffect) :
    resolve (publicParcelTransfersRule key) x = some v ↔ permits (publicParcelTransfersRule key) x v :=
  prescribed_effect _ _ _

inductive RefundAfterReassessmentQuestion where
  | ca5096x1 (facts : WrittenRefund)
  | ca5096 (facts : WrittenRefund)
  | ca5097x02 (facts : WrittenRefund)
  | ca5097x2 (facts : WrittenRefund)
  | ca5097 (facts : WrittenRefund)
  | ca5104 (facts : WrittenRefund)
  | ca5105 (facts : WrittenRefund)
  | ca5109 (facts : WrittenRefund)
  | ca5096x8 (facts : SupplementalOffset)
  deriving Repr, ToJson, FromJson

def refundAfterReassessmentPlan : RefundAfterReassessmentQuestion → Plan RegionalEffect
  | .ca5096x1 x => writtenParcelRows "5096.1" x
  | .ca5096 x => writtenParcelRows "5096" x
  | .ca5097x02 x => writtenParcelRows "5097.02" x
  | .ca5097x2 x => writtenParcelRows "5097.2" x
  | .ca5097 x => writtenParcelRows "5097" x
  | .ca5104 x => writtenParcelRows "5104" x
  | .ca5105 x => writtenParcelRows "5105" x
  | .ca5109 x => writtenParcelRows "5109" x
  | .ca5096x8 x => supplementOffsetRows "5096.8" x

abbrev refundAfterReassessmentRule := readPlan refundAfterReassessmentPlan
theorem refundAfterReassessment_cases (key : String) (x : RefundAfterReassessmentQuestion) (v : Judgments RegionalEffect) :
    resolve (refundAfterReassessmentRule key) x = some v ↔ permits (refundAfterReassessmentRule key) x v :=
  prescribed_effect _ _ _

inductive JudicialParcelRefundsQuestion where
  | ca5141 (facts : LocalRefundSuit)
  | ca5142 (facts : LocalRefundSuit)
  | ca5145 (facts : InstallmentRefundAction)
  | ca5145x5 (facts : InstallmentRefundAction)
  | ca5146 (facts : JoinedRefundAction)
  | ca5147 (facts : RefundService)
  | ca5148 (facts : JoinedRefundAction)
  | ca5151 (facts : CountyPoolRefund)
  | ca5161 (facts : NeutralForum)
  deriving Repr, ToJson, FromJson

def judicialParcelRefundsPlan : JudicialParcelRefundsQuestion → Plan RegionalEffect
  | .ca5141 x => localActionRows "5141" x
  | .ca5142 x => localActionRows "5142" x
  | .ca5145 x => installmentActionRows "5145" x
  | .ca5145x5 x => installmentActionRows "5145.5" x
  | .ca5146 x => joinedActionRows "5146" x
  | .ca5147 x => refundServiceRows "5147" x
  | .ca5148 x => joinedActionRows "5148" x
  | .ca5151 x => poolInterestRows "5151" x
  | .ca5161 x => neutralForumRows "5161" x

abbrev judicialParcelRefundsRule := readPlan judicialParcelRefundsPlan
theorem judicialParcelRefunds_cases (key : String) (x : JudicialParcelRefundsQuestion) (v : Judgments RegionalEffect) :
    resolve (judicialParcelRefundsRule key) x = some v ↔ permits (judicialParcelRefundsRule key) x v :=
  prescribed_effect _ _ _

inductive AnimalsAndAirframesQuestion where
  | ca5303 (facts : ReportableAirframe)
  | ca5367 (facts : ReportableAirframe)
  | ca5720x6 (facts : DomiciledHorse)
  | ca5722 (facts : DomiciledHorse)
  | ca5765 (facts : DomiciledHorse)
  | ca5790 (facts : DomiciledHorse)
  | ca5096x3 (facts : AirlineTaxCredit)
  deriving Repr, ToJson, FromJson

def animalsAndAirframesPlan : AnimalsAndAirframesQuestion → Plan RegionalEffect
  | .ca5303 x => airframeRows "5303" x
  | .ca5367 x => airframeRows "5367" x
  | .ca5720x6 x => horseAccountRows "5720.6" x
  | .ca5722 x => horseAccountRows "5722" x
  | .ca5765 x => horseAccountRows "5765" x
  | .ca5790 x => horseAccountRows "5790" x
  | .ca5096x3 x => airCreditRows "5096.3" x

abbrev animalsAndAirframesRule := readPlan animalsAndAirframesPlan
theorem animalsAndAirframes_cases (key : String) (x : AnimalsAndAirframesQuestion) (v : Judgments RegionalEffect) :
    resolve (animalsAndAirframesRule key) x = some v ↔ permits (animalsAndAirframesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
