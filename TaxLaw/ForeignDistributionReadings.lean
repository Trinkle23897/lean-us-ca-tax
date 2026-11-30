import TaxLaw.EarlierIncomeBothReturns

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive EarlierForeignEarnings where
  | quarterly956 (x : DistributionCycle)
  | accounting959 (x : DistributionCycle)
  | foreignTax960 (x : ReleasedTax)
  | priorCost961 (x : ForeignStockBasis)
  | individual962 (x : Overseas.IndividualElection)
  deriving Repr, FromJson, ToJson

def paidBeforePlan : EarlierForeignEarnings → Plan Effect
  | .quarterly956 x => ⟨"US:956",investmentFindings x⟩
  | .accounting959 x => ⟨"US:959",attributedIncomeRows x⟩
  | .foreignTax960 x => ⟨"US:960",section960Rows x⟩
  | .priorCost961 x => ⟨"US:961",stockBasisRows x⟩
  | .individual962 x => ⟨"US:962",electedShareholderRows x⟩

abbrev paidBeforeRule := readPlan paidBeforePlan
theorem paidBefore_cases (k : String) (q : EarlierForeignEarnings) (v : Judgments Effect) :
    resolve (paidBeforeRule k) q = some v ↔ permits (paidBeforeRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
