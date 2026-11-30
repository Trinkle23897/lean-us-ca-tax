import TaxLaw.ResourceAssessment

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SurchargeProceeding where
  | cigaretteEffect (facts : California.Date)
  | billingStart (facts : California.Date)
  | utilityDeposit (facts : AgencySecurity)
  | telephoneSplit (facts : California.Date)
  | serviceSurcharges (facts : Surcharges41024)
  | serviceSecurity (facts : AgencySecurity)
  | refusalCount (facts : RequiredReturns)
  | lithiumCommittee (facts : LithiumCommittee)
  | motorAssessment (facts : NoticeOfFuelPenalty)
  | dieselSection6 (facts : NoticeOfFuelPenalty)
  | dieselSection7 (facts : NoticeOfFuelPenalty)
  | accountRecovery (facts : FuelAccountRecovery)
  deriving Repr, ToJson, FromJson

def agencyAssessmentPlan : SurchargeProceeding → Plan Effect
  | .cigaretteEffect x => ⟨"30128",rateEffective x ⟨1989,1,1⟩ "Article in effect."⟩
  | .billingStart x => ⟨"40025",rateEffective x ⟨1983,7,1⟩ "Apply the board rate under §40016(b) for this billing period."⟩
  | .utilityDeposit x => ⟨"40036",agencySecurityLines false x⟩
  | .telephoneSplit x => ⟨"41013",emergencyLines x⟩
  | .serviceSurcharges x => ⟨"41024",telephoneLines x⟩
  | .serviceSecurity x => ⟨"41041",agencySecurityLines true x⟩
  | .refusalCount x => ⟨"46701",refusalLines x⟩
  | .lithiumCommittee x => ⟨"47110",committeeLines x⟩
  | .motorAssessment x => ⟨"8405",motorPenalty x⟩
  | .dieselSection6 x => ⟨"60706.1",dieselPenalty 60706 x⟩
  | .dieselSection7 x => ⟨"60707.1",dieselPenalty 60707 x⟩
  | .accountRecovery x => ⟨"8732.5",impairedFuelAccount x⟩

def agencyAssessmentRule := readPlan agencyAssessmentPlan
theorem agencyAssessment_cases (k : String) (x : SurchargeProceeding) (v : Judgments Effect) :
    resolve (agencyAssessmentRule k) x = some v ↔ permits (agencyAssessmentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
