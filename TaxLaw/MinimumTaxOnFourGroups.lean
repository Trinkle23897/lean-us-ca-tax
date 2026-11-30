import TaxLaw.CaliforniaMinimumOnTradeIncome

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PersonalP where
  | sec17062 (facts : MinimumBasisCA)
  deriving Repr, ToJson, FromJson

def californiaPPlan : PersonalP → Plan Effect
  | .sec17062 x => ⟨"17062",personal17062 x⟩

def ownerAMTRule := readPlan californiaPPlan
theorem ownerAMT_cases (k : String) (x : PersonalP) (v : Judgments Effect) :
    resolve (ownerAMTRule k) x = some v ↔ permits (ownerAMTRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
