import TaxLaw.StockWithinFive
namespace TaxLaw.BarrierLaw
open Lean
open Retained
structure FinanceWork where
 loanPurchaseDiscount : Bool
 remainingMonths : Nat
 optionalExtensionMonths : Nat
 securedBusinessChattelOrConditionalSale : Bool
 advancesOnRequestUpToLimitRepayable : Bool
 seriesTrustRegisteredOrCoupon : Bool
 servicesRelatedToOwnOr1504AffiliatesFinance : Bool
 deriving Repr,ToJson,FromJson
def coveredFinanceWork (x : FinanceWork) :=
 if x.loanPurchaseDiscount then !x.seriesTrustRegisteredOrCoupon &&
   (x.remainingMonths+x.optionalExtensionMonths≤144 || x.securedBusinessChattelOrConditionalSale ||
     x.advancesOnRequestUpToLimitRepayable)
 else x.servicesRelatedToOwnOr1504AffiliatesFinance
theorem renewals_matter (x : FinanceWork) (v : Bool) :
 some (coveredFinanceWork x)=some v ↔
 (v=true ↔ (x.loanPurchaseDiscount ∧ ¬x.seriesTrustRegisteredOrCoupon ∧
   (x.advancesOnRequestUpToLimitRepayable ∨ x.securedBusinessChattelOrConditionalSale ∨
    x.remainingMonths+x.optionalExtensionMonths≤144)) ∨
  (¬x.loanPurchaseDiscount ∧ x.servicesRelatedToOwnOr1504AffiliatesFinance)):=by
 rw [Option.some.injEq,Eq.comm,Bool.eq_iff_iff]
 simp [coveredFinanceWork];grind
structure LoanCompany where
 ordinaryGross : Nat
 eligibleDirectOperatingIncome : Nat
 holdingIncludingSpecifiedGrossExceptActivity : Nat
 lawfulFromQualifiedAffiliatesIncluded : Nat
 directlyAllocable162or404 : Nat
 shareholderAndFamilyServiceCompensation : Nat
 directUse167And164RealPropertyTax : Nat
 peakPrincipalToAnyTenPercentShareholder : Nat
 measuresConfirmed : Bool
 deriving Repr,FromJson,ToJson
def qualifiedFunds (x : LoanCompany) :=
 let h:=x.holdingIncludingSpecifiedGrossExceptActivity-x.lawfulFromQualifiedAffiliatesIncluded
 let d:=x.directlyAllocable162or404-x.shareholderAndFamilyServiceCompensation+
   x.directUse167And164RealPropertyTax
 if x.measuresConfirmed && x.eligibleDirectOperatingIncome≤x.ordinaryGross &&
     x.lawfulFromQualifiedAffiliatesIncluded≤x.holdingIncludingSpecifiedGrossExceptActivity &&
     x.shareholderAndFamilyServiceCompensation≤x.directlyAllocable162or404 then
   some (qualified ⟨x.ordinaryGross,x.eligibleDirectOperatingIncome,h,d,x.peakPrincipalToAnyTenPercentShareholder⟩)
 else none
def FinanceRequirements (x : LoanCompany) :=
 let earned:=x.eligibleDirectOperatingIncome
 let gross:=x.ordinaryGross
 let costs:=x.directlyAllocable162or404+x.directUse167And164RealPropertyTax
 gross>0 ∧ 100*earned≥60*gross ∧
 5*x.holdingIncludingSpecifiedGrossExceptActivity ≤ gross+5*x.lawfulFromQualifiedAffiliatesIncluded ∧
 100*costs≥5*earned+10*min earned 500000+100*x.shareholderAndFamilyServiceCompensation ∧
 x.peakPrincipalToAnyTenPercentShareholder≤5000
theorem lender_exemption (x : LoanCompany) (v : Bool) :
 qualifiedFunds x=some v ↔
 x.measuresConfirmed ∧ x.eligibleDirectOperatingIncome≤x.ordinaryGross ∧
 x.lawfulFromQualifiedAffiliatesIncluded≤x.holdingIncludingSpecifiedGrossExceptActivity ∧
 x.shareholderAndFamilyServiceCompensation≤x.directlyAllocable162or404 ∧ (v=true ↔ FinanceRequirements x) := by
 simp only [qualifiedFunds,qualified,FinanceRequirements]
 have eqb (b : Bool) : b=v ↔ (v=true ↔ b=true):=by cases v <;>cases b <;>decide
 split
 · rename_i h
   simp only [Bool.and_eq_true,decide_eq_true_eq] at h
   rw [Option.some.injEq,eqb]
   simp only [Bool.and_eq_true,decide_eq_true_eq,h.1.1.1,h.1.1.2,h.1.2,h.2,true_and]
   apply iff_congr Iff.rfl
   omega
 · simp_all;grind
def lenderBook (peak : Nat) : LoanCompany :=
 ⟨1000000,600000,210000,10000,70000,10000,20000,peak,true⟩
end TaxLaw.BarrierLaw
