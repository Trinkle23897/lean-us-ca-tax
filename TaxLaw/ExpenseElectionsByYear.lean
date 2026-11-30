import TaxLaw.BondCallsAndExchanges

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ExpenseElectionsByYearFacts where
  | secUS_171 (facts : Bond171)
  | secUS_173 (facts : MinimumLaw.Circulation)
  | secUS_175 (facts : Conservation175)
  | secUS_180 (facts : ExpenseLaw.ConditionLand)
  | secUS_190 (facts : ExpenseLaw.Removal)
  | secUS_193 (facts : MinimumLaw.Injection)
  | secUS_194 (facts : TreePlanting)
  | secUS_195 (facts : CompanyGroupLaw.StartupFacts)
  | secUS_198 (facts : CleanProperty)
  deriving Repr, ToJson, FromJson

def electedRecoveryPlan : ExpenseElectionsByYearFacts → Plan Effect
  | .secUS_171 x => ⟨"US:171",lines171 x⟩
  | .secUS_173 x => ⟨"US:173",lines173 x⟩
  | .secUS_175 x => ⟨"US:175",lines175 x⟩
  | .secUS_180 x => ⟨"US:180",lines180 x⟩
  | .secUS_190 x => ⟨"US:190",lines190 x⟩
  | .secUS_193 x => ⟨"US:193",lines193 x⟩
  | .secUS_194 x => ⟨"US:194",trees194 x⟩
  | .secUS_195 x => ⟨"US:195",lines195 x⟩
  | .secUS_198 x => ⟨"US:198",lines198 x⟩

def electedRecoveryRule := readPlan electedRecoveryPlan
theorem electedRecovery_cases (k : String) (x : ExpenseElectionsByYearFacts) (v : Judgments Effect) :
    resolve (electedRecoveryRule k) x = some v ↔ permits (electedRecoveryRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
