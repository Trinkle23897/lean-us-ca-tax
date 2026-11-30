import TaxLaw.ExemptFiscalPeriod

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive CommunityPropertyFilingFacts where
  | secCA_270_RTC270_200277517 (facts : ExemptRollPeriod)
  | secCA_272_RTC272_200347112_5 (facts : ExemptRollPeriod)
  | secCA_271_RTC271_2025723 (facts : ExemptRollPeriod)
  | secCA_271_RTC271_20033162 (facts : ExemptRollPeriod)
  | secCA_271_5_RTC271_5_2025724 (facts : ExemptEntityKind × California.Date × Bool)
  | secCA_271_5_RTC271_5_20113518 (facts : ExemptEntityKind × California.Date × Bool)
  deriving Repr, ToJson, FromJson

def fiscalConcessionPlan : CommunityPropertyFilingFacts → Plan Effect
  | .secCA_270_RTC270_200277517 x => ⟨"CA:270@RTC270.200277517",ExemptRollPeriod.annualRows x⟩
  | .secCA_272_RTC272_200347112_5 x => ⟨"CA:272@RTC272.200347112.5",ExemptRollPeriod.correctionRows x⟩
  | .secCA_271_RTC271_2025723 x => ⟨"CA:271@RTC271.2025723",ExemptRollPeriod.rows x false⟩
  | .secCA_271_RTC271_20033162 x => ⟨"CA:271@RTC271.20033162",ExemptRollPeriod.rows x true⟩
  | .secCA_271_5_RTC271_5_2025724 x => ⟨"CA:271.5@RTC271.5.2025724",transferredEntityRows x false⟩
  | .secCA_271_5_RTC271_5_20113518 x => ⟨"CA:271.5@RTC271.5.20113518",transferredEntityRows x true⟩

def fiscalConcessionRule := readPlan fiscalConcessionPlan
theorem fiscalConcession_cases (k : String) (x : CommunityPropertyFilingFacts) (v : Judgments Effect) :
    resolve (fiscalConcessionRule k) x = some v ↔ permits (fiscalConcessionRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
