import TaxLaw.RecoveryEffects

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive QualifiedLand where
  | ruralEstate (facts : SpecialFarmCase)
  deriving Repr, ToJson, FromJson

def qualifiedLandPlan : QualifiedLand → Plan Effect
  | .ruralEstate x => ⟨"US:2032A",ruralEstateLines x⟩

def qualifiedUseRule := readPlan qualifiedLandPlan
theorem qualifiedUse_cases (k : String) (x : QualifiedLand) (v : Judgments Effect) :
    resolve (qualifiedUseRule k) x = some v ↔ permits (qualifiedUseRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
