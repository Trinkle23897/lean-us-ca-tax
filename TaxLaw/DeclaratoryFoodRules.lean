import TaxLaw.FoodAndDiningRelief
import TaxLaw.AgricultureAndSpecificGoods
namespace TaxLaw.SaleExemptionsLaw
open Lean
/-- The 2026 clarifying text does not by itself create a new 2025
category. Classification as food still leaves §6359(d) to test. -/
theorem date_of_formula_wording (d : California.Date) (p : Dine.Formula)
    (was : d.valid2025) (formula : Dine.infant p) :
    Dine.basisFor d.stamp = .priorInterpretation ∧
    Dine.foodProduct (.formula p)=some true := by
 refine ⟨Dine.basis_in_2025 d was,?_⟩
 simp [Dine.foodProduct,formula]

theorem declaratory_clause (x : Dine.Counter) :
 10 ∉ Dine.exclusionGrounds x.sale.item := Dine.no_third_category _

theorem failed_launch (intended capable specialFuel : Bool) :
 Products.sector (.space intended capable specialFuel true)=
 Products.sector (.space intended capable specialFuel false) := rfl
end TaxLaw.SaleExemptionsLaw
