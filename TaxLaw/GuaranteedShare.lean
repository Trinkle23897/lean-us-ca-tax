import TaxLaw.PartnerServices
namespace TaxLaw.BarrierLaw
open Lean
/-- Nonresident for the period of the partner payment.
    The partnership's allocation/apportionment and the split
    among types come from the independent K-1 analysis. §17854
    does not ask where the partner worked. Applying §162 to the
    firm never overrides §263. -/
structure Guarantee where
 services : Bool
 fixedRegardlessOfIncome : Nat
 partnershipIncomePercentageAmount : Nat
 amountOtherwiseDeductibleUnder162 : Nat
 otherwiseDeductibleButCapitalUnder263 : Nat
 californiaFractionAsIfDistributive : California.Enterprise.Factor
 allocationConfirmed : Bool
 deriving Repr,FromJson,ToJson
structure Classified where
 includedByPartner : Nat
 deductibleNowByFirm : Nat
 capitalization : Nat
 notUnder707c : Nat
 californiaSourceForNonresident : Nat
 deriving Repr,DecidableEq,ToJson
def apportion (f : California.Enterprise.Factor) (n : Nat) :=
 (n*f.here+f.total/2)/f.total
def forServicesOrCapital (x : Guarantee) : Option Classified :=
 let f:=x.californiaFractionAsIfDistributive
 let d:=x.amountOtherwiseDeductibleUnder162
 let capital:=x.otherwiseDeductibleButCapitalUnder263
 if !x.allocationConfirmed || !properPart f || capital>d || d>x.fixedRegardlessOfIncome then none
 else some ⟨x.fixedRegardlessOfIncome,d-capital,capital,x.partnershipIncomePercentageAmount,
   apportion f x.fixedRegardlessOfIncome⟩
def PaidByFirm (x : Guarantee) (v : Classified) :=
 let f:=x.californiaFractionAsIfDistributive
 x.allocationConfirmed ∧ 0<f.total ∧ f.here≤f.total ∧
 v.includedByPartner=x.fixedRegardlessOfIncome ∧ v.notUnder707c=x.partnershipIncomePercentageAmount ∧
 v.deductibleNowByFirm+v.capitalization=x.amountOtherwiseDeductibleUnder162 ∧
 v.capitalization=x.otherwiseDeductibleButCapitalUnder263 ∧
 v.deductibleNowByFirm+v.capitalization≤v.includedByPartner ∧
 v.californiaSourceForNonresident=apportion f v.includedByPartner
theorem before_capitalization (x : Guarantee) (v : Classified) :
 forServicesOrCapital x=some v ↔ PaidByFirm x v := by
 cases v
 simp [forServicesOrCapital,PaidByFirm,properPart];grind
theorem fully_in_state (n total : Nat) (pos : 0<total) :
 apportion ⟨total,total⟩ n=n := by
 unfold apportion; dsimp
 rw [Nat.mul_comm n total,Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega:total/2<total),Nat.add_zero]
def guaranteedAmount (service : Bool) (ca : Nat) : Guarantee :=
 ⟨service,40000,0,40000,3000,⟨ca,100⟩,true⟩
end TaxLaw.BarrierLaw
