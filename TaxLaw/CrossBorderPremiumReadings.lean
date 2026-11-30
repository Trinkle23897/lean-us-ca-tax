import TaxLaw.ForeignInsurerMinimum
import TaxLaw.PolicyCostRules

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CrossBorderCarrierIssue where
  | adjoining814 (x : ContiguousCompany)
  | foreignCredit841 (x : CarrierCreditCap)
  | minimum842 (x : CarrierMinimum)
  | calendar843 (x : Option California.Date)
  | adjust845 (x : Bool × Bool × Bool)
  | capitalize848 (x : CostStatement)
  deriving Repr, FromJson, ToJson

def crossBorderPremiumsPlan : CrossBorderCarrierIssue → Plan Effect
  | .adjoining814 x => ⟨"US:814",adjoiningBranchRows x⟩
  | .foreignCredit841 x => ⟨"US:841",insurerCreditRows x⟩
  | .minimum842 x => ⟨"US:842",foreignCarrierRows x⟩
  | .calendar843 x => ⟨"US:843",insurerPeriodRows x⟩
  | .adjust845 x => ⟨"US:845",conditions845 x⟩
  | .capitalize848 x => ⟨"US:848",costStatementRows x⟩

abbrev crossBorderPremiumsRule := readPlan crossBorderPremiumsPlan
theorem crossBorderPremiums_cases (k : String) (q : CrossBorderCarrierIssue) (v : Judgments Effect) :
    resolve (crossBorderPremiumsRule k) q = some v ↔ permits (crossBorderPremiumsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
