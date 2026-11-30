import TaxLaw.DeferredBenefitsInCalifornia

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RetirementOfResident where
  | sec17501 (facts : RetirementPeriod)
  | sec17501_5 (facts : RetirementLaw.Portage)
  | sec17501_7 (facts : RetirementLaw.Portage)
  | sec17501_8 (facts : CatchupChange)
  | sec17504 (facts : RetirementLaw.Unreturned × RetirementLaw.BeneficiaryReturn)
  | sec17507 (facts : IncomeOnOldIRA)
  | sec17508_2 (facts : Nat × RetirementLaw.AdditionalClause × RetirementLaw.BrokenPlan)
  deriving Repr, ToJson, FromJson

def residentRetirementPlan : RetirementOfResident → Plan Effect
  | .sec17501 x => ⟨"17501",retirementAdjustments x⟩
  | .sec17501_5 x => ⟨"17501.5",portability641 x⟩
  | .sec17501_7 x => ⟨"17501.7",portability647 x⟩
  | .sec17501_8 x => ⟨"17501.8",californiaIRAChanges x⟩
  | .sec17504 x => ⟨"17504",trustPaymentLines x⟩
  | .sec17507 x => ⟨"17507",basisFromIRA x⟩
  | .sec17508_2 x => ⟨"17508.2",lower409 x⟩

def planParticipantStateRule := readPlan residentRetirementPlan
theorem planParticipantState_cases (k : String) (x : RetirementOfResident) (v : Judgments Effect) :
    resolve (planParticipantStateRule k) x = some v ↔ permits (planParticipantStateRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
