import TaxLaw.WorkCreditForFormerFosterYouth

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateBenefitQuestions where
  | sec17052 (facts : BenefitFilings)
  | sec17052_1 (facts : BenefitFilings)
  | sec17052_2 (facts : BenefitFilings)
  deriving Repr, ToJson, FromJson

def stateWorkingHousehold : StateBenefitQuestions → Plan Effect
  | .sec17052 x => ⟨"17052",earnedRowsCA x⟩
  | .sec17052_1 x => ⟨"17052.1",youngChildRows x⟩
  | .sec17052_2 x => ⟨"17052.2",formerFosterRows x⟩

def stateWorkerRule := readPlan stateWorkingHousehold
theorem stateWorker_cases (k : String) (x : StateBenefitQuestions) (v : Judgments Effect) :
    resolve (stateWorkerRule k) x = some v ↔ permits (stateWorkerRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
