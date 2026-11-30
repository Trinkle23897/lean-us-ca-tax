import TaxLaw.PreferenceAndSuspendedLoss

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PersonalMinimumLedger where
  | secUS_53 (facts : CreditYears53)
  | secUS_55 (facts : MinimumComputation)
  | secUS_56 (facts : AlternativeAdjustments56)
  | secUS_57 (facts : MinimumPreferences)
  | secUS_58 (facts : FarmGroup58)
  deriving Repr, ToJson, FromJson

def minimumLedgerPlan : PersonalMinimumLedger → Plan Effect
  | .secUS_53 x => ⟨"US:53",minimumRows53 x⟩
  | .secUS_55 x => ⟨"US:55",paragraphs55 x⟩
  | .secUS_56 x => ⟨"US:56",account56 x⟩
  | .secUS_57 x => ⟨"US:57",preferenceRows57 x⟩
  | .secUS_58 x => ⟨"US:58",farmRows58 x⟩

def minimumLedgerRule := readPlan minimumLedgerPlan
theorem minimumLedger_cases (k : String) (x : PersonalMinimumLedger) (v : Judgments Effect) :
    resolve (minimumLedgerRule k) x = some v ↔ permits (minimumLedgerRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
