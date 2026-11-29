import TaxLaw.JoinedIssuerRules
namespace TaxLaw.EnterpriseLaw
open Lean
def alternatives := [Code.federal,.insurer,.foreign]
def ForeignOrder (x : ForeignFirm) (o : Overseas) (v : RegularBase) :=
    Gives .federal (.regular ⟨⟨.ordinary,false⟩,v.taxable⟩) (.regular .subjectTo882) ∧
    Gives .foreign (.eci x) (.eci (some o)) ∧
      v.regularBeforeCreditsCents = 21*v.taxable ∧ o.incomes.grossFor11Or55Or59A.isSome
theorem foreign_under_both (x : ForeignFirm) (o : Overseas) (v : RegularBase)
    (ok : section882 x = some (some o)) (chg : o.ordinary = some v) :
     ForeignOrder x o v := by
  obtain ⟨t,k⟩ := domestic_rate_on_connected_only x o v ok chg
  refine ⟨?_,?_,k⟩
  · simp [entered,findRule,ByText.fromRule,t]
  · simp [entered,findRule,ByText.fromRule,ok]
def SavingsOrder (x : SeparateBooks) (b n : Nat) :=
    Gives .federal (.regular ⟨⟨if replace11 x then .savings594 else .ordinary,true⟩,b⟩)
       (.regular (.special .savings594 false)) ∧
    Gives .insurer (.departments x) (.departments (some n)) ∧
    n = x.businessPartialTaxWithoutDepartment+x.departmentOnlyTaxUnderL
theorem in_place_of_ordinary (x : SeparateBooks) (b n : Nat) (ok : sumInstead x = some n) :
   SavingsOrder x b n := by
  obtain ⟨k,t⟩ := savings_replace11 x n b ok
  refine ⟨?_,?_,k⟩
  · simp [entered,findRule,ByText.fromRule,t]
  · simp [entered,findRule,ByText.fromRule,ok]
end TaxLaw.EnterpriseLaw
