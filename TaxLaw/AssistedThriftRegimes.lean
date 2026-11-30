import TaxLaw.BankAidAndRecapture

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive BankIncomeCases where
  | thrift593 (x : ThriftEvent)
  | aid597 (x : BankAssistance)
  | merger24322 (x : BankAssistance)
  deriving Repr, FromJson, ToJson

def thriftRulesPlan : BankIncomeCases → Plan Effect
  | .thrift593 x => ⟨"US:593",thriftDistributionRows x⟩
  | .aid597 x => ⟨"US:597",bankAssistanceRows x⟩
  | .merger24322 x => ⟨"24322",oldThriftAssistanceRows x⟩

abbrev thriftRulesRule := readPlan thriftRulesPlan
theorem thriftRules_cases (k : String) (q : BankIncomeCases) (v : Judgments Effect) :
    resolve (thriftRulesRule k) q = some v ↔ permits (thriftRulesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
