import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products
/-! The event predicates refer to the organization and assistance
requirements in each section. For §6363.3, the inputs are nonnegative
net income and the amount applied to the statutory services. -/
def sellerTerms : Seller → Terms
 | .flag veteran us use => claim "6359.3" (veteran && us) (!use) .consumer
 | .warBracelet welfare pow use => claim "6360" (welfare && pow) (!use) .consumer
 | .lapelPin charter memorial => claim "6360.1" charter (!memorial)
 | .youth qualifies item event use => claim "6361" (qualifies && item) (!event || !use) .consumer
 | .art agency artist occasional use cents =>
     claim "6361.1" (agency && artist && occasional && use) (cents>2000) .consumer
 | .yearbook educational toStudents => claim "6361.5" educational (!toStudents) .consumer
 | .shelter benefits spends n => claim "6363.2" (benefits && spends && n>0) (n>1)
 | .chronic y store used funding paid net =>
     claim "6363.3" (store && used && funding) (y≥2029 || 100*paid < 75*net)
 | .militaryThrift base society => claim "6363.4" base (!society)
 | .auxiliary qualified localNonGovt use =>
     claim "6370" qualified (!localNonGovt || !use) .consumer
 | .rummage authorized localNonGovt use years =>
     claim "6370.5" (authorized && years≥5) (!localNonGovt || !use) .consumer
 | .elderly low program price cost => claim "6374" (low && program) (price>cost)
 | .poverty charity made help => claim "6375" (charity && made) (!help)
 | .children y charitable free => claim "6375.5" (charitable && free) (y<2014)
 | .commonKitchen owners ate age => claim "6376.5" (owners && ate) (age<62)

theorem sellers_roles (x : Seller) : charity x=(sellerTerms x).classify := by
 cases x <;> simp [charity,sellerTerms,Terms.classify,claim,on] <;> grind

def charitable (k : String) (x : Seller) := byNumber k (charity x)

theorem sales_organization (k : String) (x : Seller) (v : Effect) :
 charitable k x=some v ↔ entitlement (sellerTerms x) k v := by
 rw [charitable,sellers_roles,authorized_effect]

def artSale (cents : Nat) := buy (.nonprofit (.art true true true true cents)) cents

theorem artwork_limit_and_direction :
 (priceBill (artSale 2000)).toOption.map PriceResult.extent=some .consumer ∧
 (priceBill {artSale 2000 with saleOrUse:=.taxableUse}).toOption=none ∧
 (priceBill (artSale 2001)).toOption.map PriceResult.taxCents=some 180 := by decide +kernel
end TaxLaw.SaleExemptionsLaw
