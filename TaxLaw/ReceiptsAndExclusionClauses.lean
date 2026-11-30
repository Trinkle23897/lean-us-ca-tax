import TaxLaw.SettledFamilyAmounts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ReceiptsAndExclusionClausesFacts where
  | secUS_102 (facts : HealthPay.Gift)
  | secUS_103 (facts : Coupon.Issuer × Alt.Bond)
  | secUS_104 (facts : PersonalInjury104)
  | secUS_110 (facts : Lender.Buildout × ProtectedLaw.LeaseInformation)
  | secUS_111 (facts : RecoveredDeduction111)
  | secUS_115 (facts : Lender.PublicIncome)
  | secUS_118 (facts : Lender.Capital × ProtectedLaw.Challenge118)
  | secUS_130 (facts : HealthPay.Assignment)
  | secUS_131 (facts : List (ProtectedLaw.FosterCase × Nat))
  deriving Repr, ToJson, FromJson

def settlementRolesPlan : ReceiptsAndExclusionClausesFacts → Plan Effect
  | .secUS_102 x => ⟨"US:102",giftRows102 x⟩
  | .secUS_103 x => ⟨"US:103",bondRows103 x⟩
  | .secUS_104 x => ⟨"US:104",injuryRows104 x⟩
  | .secUS_110 x => ⟨"US:110",leases110 x⟩
  | .secUS_111 x => ⟨"US:111",recoveryRows111 x⟩
  | .secUS_115 x => ⟨"US:115",publicMoney115 x⟩
  | .secUS_118 x => ⟨"US:118",capitalRows118 x⟩
  | .secUS_130 x => ⟨"US:130",assignmentRows130 x⟩
  | .secUS_131 x => ⟨"US:131",fosterRows131 x⟩

def settlementRolesRule := readPlan settlementRolesPlan
theorem settlementRoles_cases (k : String) (x : ReceiptsAndExclusionClausesFacts) (v : Judgments Effect) :
    resolve (settlementRolesRule k) x = some v ↔ permits (settlementRolesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.IncomeDeductionsLaw
