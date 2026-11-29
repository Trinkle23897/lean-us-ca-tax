import TaxLaw.CorrespondingSchedules
namespace TaxLaw.StockExclusionLaw
open Lean
/-- Same holder, different denominators immediately before each
    purchase. At equality the related redemptions are de minimis. -/
def redeemed (second : Nat) : QSBS.Stock :=
 let a : QSBS.Purchase:=⟨⟨2016,5,9⟩,12000,12000,true,10000000,1000000,.ordinary⟩
 let b : QSBS.Purchase:=⟨⟨2017,7,2⟩,second,second,true,12000000,1500000,.ordinary⟩
 {raised 2016 1 20000 600000 with openingValueBeforeRedemptions:=8000000,purchases:=[a,b]}
theorem as_of_each_purchase :
 qualified true (redeemed 12000)=some true ∧ qualified true (redeemed 12001)=some false ∧
 qualified true {redeemed 12000 with periodsCoverSubstantiallyAll:=false}=none ∧
 qualified true {redeemed 12001 with periodsCoverSubstantiallyAll:=false}=some false := by decide +kernel
end TaxLaw.StockExclusionLaw
