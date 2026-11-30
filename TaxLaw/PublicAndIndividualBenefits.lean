import TaxLaw.RuralLoanProceeds

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PublicAndIndividualBenefitsFacts where
  | secUS_126 (facts : Recovery.Land)
  | secUS_135 (facts : QualifiedBonds135)
  | secUS_136 (facts : Recovery.Customer)
  | secUS_138 (facts : MedicalSavings138)
  | secUS_139D (facts : Redress.Benefit)
  | secUS_139E (facts : ProtectedLaw.Sponsor × Redress.Welfare)
  | secUS_139G (facts : Redress.Alaska × ProtectedLaw.Writing)
  | secUS_139L (facts : FarmCollateral)
  | secUS_140 (facts : Redress.FederalExemption)
  deriving Repr, ToJson, FromJson

def otherBenefitsPlan : PublicAndIndividualBenefitsFacts → Plan Effect
  | .secUS_126 x => ⟨"US:126",conservationRows126 x⟩
  | .secUS_135 x => ⟨"US:135",savingsBondsRows x⟩
  | .secUS_136 x => ⟨"US:136",saver136 x⟩
  | .secUS_138 x => ⟨"US:138",medicalAdvantage138 x⟩
  | .secUS_139D x => ⟨"US:139D",tribalMedical x⟩
  | .secUS_139E x => ⟨"US:139E",tribalWelfare x⟩
  | .secUS_139G x => ⟨"US:139G",settlementTrust139G x⟩
  | .secUS_139L x => ⟨"US:139L",ruralRows139L x⟩
  | .secUS_140 x => ⟨"US:140",externalAuthority140 x⟩

def otherBenefitsRule := readPlan otherBenefitsPlan
theorem otherBenefits_cases (k : String) (x : PublicAndIndividualBenefitsFacts) (v : Judgments Effect) :
    resolve (otherBenefitsRule k) x = some v ↔ permits (otherBenefitsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
