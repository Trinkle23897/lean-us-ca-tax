import TaxLaw.MemberCreditYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CreditYearQuery where
  | sec17039 (facts : CreditTurnFacts)
  | sec17039_2 (facts : EarlyClaims)
  | sec17052_10 (facts : MemberCreditQuery)
  | sec17052_11 (facts : MemberCreditQuery)
  | sec17053_5 (facts : TenantBudget)
  deriving Repr, ToJson, FromJson

def creditsAtTheirTurn : CreditYearQuery → Plan Effect
  | .sec17039 x => ⟨"17039",creditRankRows x⟩
  | .sec17039_2 x => ⟨"17039.2",oldCreditRows x⟩
  | .sec17052_10 x => ⟨"17052.10",memberLines false x⟩
  | .sec17052_11 x => ⟨"17052.11",memberLines true x⟩
  | .sec17053_5 x => ⟨"17053.5",rentedRows x⟩

def creditTurnRule := readPlan creditsAtTheirTurn
theorem creditTurn_cases (k : String) (x : CreditYearQuery) (v : Judgments Effect) :
    resolve (creditTurnRule k) x = some v ↔ permits (creditTurnRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
