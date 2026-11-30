import TaxLaw.SalesAndInstallments

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive AssetAndSalesRulesFacts where
  | secUS_1033 (facts : Recovery1033)
  | secUS_1038 (facts : Disposition.Repossession)
  | secUS_1055 (facts : Disposition.Ground)
  | secUS_1058 (facts : Disposition.Loan)
  | secUS_1059A (facts : Disposition.Customs)
  | secUS_1060 (facts : Acquisition1060)
  | secUS_1063 (facts : Bool)
  | secUS_1043 (facts : Divestiture)
  | secUS_1061 (facts : InterestGains)
  | secUS_1062 (facts : FarmInstallment)
  deriving Repr, ToJson, FromJson

def saleAndReplacementPlan : AssetAndSalesRulesFacts → Plan Effect
  | .secUS_1033 x => ⟨"US:1033",Recovery1033.lines x⟩
  | .secUS_1038 x => ⟨"US:1038",repossessed1038 x⟩
  | .secUS_1055 x => ⟨"US:1055",rent1055 x⟩
  | .secUS_1058 x => ⟨"US:1058",exchangeLoan x⟩
  | .secUS_1059A x => ⟨"US:1059A",customsCost x⟩
  | .secUS_1060 x => ⟨"US:1060",Acquisition1060.lines x⟩
  | .secUS_1063 x => ⟨"US:1063",vesselDirection x⟩
  | .secUS_1043 x => ⟨"US:1043",Divestiture.lines x⟩
  | .secUS_1061 x => ⟨"US:1061",InterestGains.lines x⟩
  | .secUS_1062 x => ⟨"US:1062",FarmInstallment.lines x⟩

def saleAndReplacementRule := readPlan saleAndReplacementPlan
theorem saleAndReplacement_cases (k : String) (x : AssetAndSalesRulesFacts) (v : Judgments Effect) :
    resolve (saleAndReplacementRule k) x = some v ↔ permits (saleAndReplacementRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
