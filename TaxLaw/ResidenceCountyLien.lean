import TaxLaw.ServicingCountyClaim

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ResidenceCountyLienFacts where
  | secCA_20802_RTC20802_20113693 (facts : SeniorCountyClaim)
  | secCA_20803_RTC20803_20113693 (facts : SeniorCountyClaim)
  | secCA_20804_RTC20804_20113693 (facts : SeniorCountyClaim)
  | secCA_20808_RTC20808_20113693 (facts : SeniorCountyClaim)
  | secCA_20811_RTC20811_20113693 (facts : SeniorCountyClaim)
  | secCA_20812_RTC20812_20113693 (facts : SeniorCountyClaim)
  | secCA_20813_RTC20813_20113693 (facts : CountyLoan)
  | secCA_20814_RTC20814_20113693 (facts : CountyLoan)
  | secCA_20815_RTC20815_20113693 (facts : CountyLoan)
  | secCA_20816_RTC20816_20113693 (facts : CountyLoan)
  | secCA_20817_RTC20817_20113693 (facts : CountyLoan)
  | secCA_20821_RTC20821_20113693 (facts : CountyLoan)
  | secCA_20823_RTC20823_20113693 (facts : CountyLoan)
  deriving Repr, ToJson, FromJson

def seniorCountyPlan : ResidenceCountyLienFacts → Plan Effect
  | .secCA_20802_RTC20802_20113693 x => ⟨"CA:20802@RTC20802.20113693",SeniorCountyClaim.eligibility x⟩
  | .secCA_20803_RTC20803_20113693 x => ⟨"CA:20803@RTC20803.20113693",SeniorCountyClaim.receipts x⟩
  | .secCA_20804_RTC20804_20113693 x => ⟨"CA:20804@RTC20804.20113693",SeniorCountyClaim.ownership x⟩
  | .secCA_20808_RTC20808_20113693 x => ⟨"CA:20808@RTC20808.20113693",SeniorCountyClaim.home x⟩
  | .secCA_20811_RTC20811_20113693 x => ⟨"CA:20811@RTC20811.20113693",SeniorCountyClaim.process x⟩
  | .secCA_20812_RTC20812_20113693 x => ⟨"CA:20812@RTC20812.20113693",SeniorCountyClaim.window x⟩
  | .secCA_20813_RTC20813_20113693 x => ⟨"CA:20813@RTC20813.20113693",CountyLoan.records x⟩
  | .secCA_20814_RTC20814_20113693 x => ⟨"CA:20814@RTC20814.20113693",CountyLoan.change x⟩
  | .secCA_20815_RTC20815_20113693 x => ⟨"CA:20815@RTC20815.20113693",CountyLoan.release x⟩
  | .secCA_20816_RTC20816_20113693 x => ⟨"CA:20816@RTC20816.20113693",CountyLoan.accelerate x⟩
  | .secCA_20817_RTC20817_20113693 x => ⟨"CA:20817@RTC20817.20113693",CountyLoan.keep x⟩
  | .secCA_20821_RTC20821_20113693 x => ⟨"CA:20821@RTC20821.20113693",CountyLoan.rate x⟩
  | .secCA_20823_RTC20823_20113693 x => ⟨"CA:20823@RTC20823.20113693",CountyLoan.impounds x⟩

def seniorCountyRule := readPlan seniorCountyPlan
theorem seniorCounty_cases (k : String) (x : ResidenceCountyLienFacts) (v : Judgments Effect) :
    resolve (seniorCountyRule k) x = some v ↔ permits (seniorCountyRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
