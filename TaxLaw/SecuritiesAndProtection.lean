import TaxLaw.MatchingOffsets

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive SecuritiesAndProtectionFacts where
  | secUS_1091 (facts : SecurityPair)
  | secUS_1092 (facts : OffsetFile)
  deriving Repr, ToJson, FromJson

def deferringShareLossPlan : SecuritiesAndProtectionFacts → Plan Effect
  | .secUS_1091 x => ⟨"US:1091",SecurityPair.lines x⟩
  | .secUS_1092 x => ⟨"US:1092",OffsetFile.lines x⟩

def deferringShareLossRule := readPlan deferringShareLossPlan
theorem deferringShareLoss_cases (k : String) (x : SecuritiesAndProtectionFacts) (v : Judgments Effect) :
    resolve (deferringShareLossRule k) x = some v ↔ permits (deferringShareLossRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
