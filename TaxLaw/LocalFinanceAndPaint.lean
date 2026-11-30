import TaxLaw.VotedRetailAssessments

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalFinanceAndPaintFacts where
  | secCA_7287_RTC7287_199014111 (facts : MarkingSale)
  | secCA_7287_2_RTC7287_2_199014111 (facts : MarkingSale)
  | secCA_7287_6_RTC7287_6_199014111 (facts : MarkingSale)
  | secCA_7287_10_RTC7287_10_199014111 (facts : MarkingSale)
  | secCA_7288_1_RTC7288_1_199110242 (facts : DistrictPlan)
  | secCA_7288_2_RTC7288_2_199110242 (facts : DistrictPlan)
  | secCA_7288_3_RTC7288_3_20012517 (facts : DistrictPlan)
  | secCA_7288_4_RTC7288_4_199110242 (facts : DistrictPlan)
  | secCA_7288_6_RTC7288_6_199110242 (facts : DistrictPlan)
  deriving Repr, ToJson, FromJson

def countyPurposesPlan : LocalFinanceAndPaintFacts → Plan Effect
  | .secCA_7287_RTC7287_199014111 x => ⟨"CA:7287@RTC7287.199014111",MarkingSale.rate x⟩
  | .secCA_7287_2_RTC7287_2_199014111 x => ⟨"CA:7287.2@RTC7287.2.199014111",MarkingSale.years x⟩
  | .secCA_7287_6_RTC7287_6_199014111 x => ⟨"CA:7287.6@RTC7287.6.199014111",MarkingSale.earmark x⟩
  | .secCA_7287_10_RTC7287_10_199014111 x => ⟨"CA:7287.10@RTC7287.10.199014111",MarkingSale.claim x⟩
  | .secCA_7288_1_RTC7288_1_199110242 x => ⟨"CA:7288.1@RTC7288.1.199110242",DistrictPlan.charter x⟩
  | .secCA_7288_2_RTC7288_2_199110242 x => ⟨"CA:7288.2@RTC7288.2.199110242",DistrictPlan.members x⟩
  | .secCA_7288_3_RTC7288_3_20012517 x => ⟨"CA:7288.3@RTC7288.3.20012517",DistrictPlan.vote x⟩
  | .secCA_7288_4_RTC7288_4_199110242 x => ⟨"CA:7288.4@RTC7288.4.199110242",DistrictPlan.window x⟩
  | .secCA_7288_6_RTC7288_6_199110242 x => ⟨"CA:7288.6@RTC7288.6.199110242",DistrictPlan.floor x⟩

def countyPurposesRule := readPlan countyPurposesPlan
theorem countyPurposes_cases (k : String) (x : LocalFinanceAndPaintFacts) (v : Judgments Effect) :
    resolve (countyPurposesRule k) x = some v ↔ permits (countyPurposesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
