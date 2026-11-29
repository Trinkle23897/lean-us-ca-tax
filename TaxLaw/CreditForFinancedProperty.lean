import TaxLaw.ServiceCompanyTax
namespace TaxLaw.BarrierLaw
open Lean
open Passive
-- Eight bases in §49(a)(1)(C). Supply qualifying basis, rather
-- than project cost, and nonoverlapping §38-allocated tranches,
-- including protected principal and disqualifying insider debt.
inductive BasisFor
 | rehab | energy | advancedCoal | gasification | energyProject
 | manufacturing | cleanFacility | storage | other
 deriving Repr,DecidableEq,FromJson,ToJson
structure CreditInvestment where
 use : BasisFor
 atRiskUnder465 : Bool
 basis : Nat
 purchasedFromRelatedAtYearEnd : Bool
 shareOfNonrecourse : List Finance
 stockDebtLegacyRulesAndCurrentServiceYearConfirmed : Bool
 deriving Repr,FromJson,ToJson
def initialInvestment (x : CreditInvestment) : Investment :=
 ⟨x.use != .other && x.atRiskUnder465,x.basis,x.purchasedFromRelatedAtYearEnd,x.shareOfNonrecourse⟩
def checkInitial (x : CreditInvestment) :=
 if x.stockDebtLegacyRulesAndCurrentServiceYearConfirmed then some (creditBaseCase (initialInvestment x))
 else none
def barredPrincipal (x : CreditInvestment) (a : Finance) :=
 if x.purchasedFromRelatedAtYearEnd ∨ 5*(x.shareOfNonrecourse.map Finance.allocated).sum > 4*x.basis ∨
    a.convertible ∨ ¬(a.lender.governmentOrGovernmentGuaranteed ∨ independent false a.lender)
 then a.allocated else 0
def ReducedCredit (x : CreditInvestment) (v : CreditBase) :=
 x.stockDebtLegacyRulesAndCurrentServiceYearConfirmed ∧
 (v.applies ↔ x.use≠.other ∧ x.atRiskUnder465) ∧
 v.nonQualified=(if v.applies then (x.shareOfNonrecourse.map (barredPrincipal x)).sum else 0) ∧
 v.left=x.basis-v.nonQualified
theorem all_of_the_debt (x : CreditInvestment) (v : CreditBase) :
 checkInitial x=some v ↔ ReducedCredit x v := by
 have h:nonqualified (initialInvestment x)=(x.shareOfNonrecourse.map (barredPrincipal x)).sum := by
  unfold nonqualified
  congr 2
  funext f
  simp [qualifiesDebt,nonrecourseTotal,initialInvestment,barredPrincipal];grind
 simp only [checkInitial,ReducedCredit,creditBaseCase,initialBase,h]
 rcases v with ⟨a,n,l⟩
 cases a <;>simp [initialInvestment] <;>grind
def splitDebt (total : Nat) : CreditInvestment :=
 let shares:=(exampleBase (total/2)).nonrecourseTranches++(exampleBase (total-total/2)).nonrecourseTranches
 ⟨.storage,true,100000,false,shares,true⟩
structure ShareholderDebt where
 lender : Lender
 recourseAtS : Bool
 active : Bool
 managerWholeTwelve : Bool
 nonOwners : Nat
 deriving Repr,ToJson,FromJson
def liableAtShareholder (x : ShareholderDebt) :=
 deemedSLiability x.lender x.recourseAtS x.active x.managerWholeTwelve x.nonOwners
theorem three_nonowners (x : ShareholderDebt) (v : Bool) :
 some (liableAtShareholder x)=some v ↔
 (v=true ↔ x.active ∧ x.managerWholeTwelve ∧ x.nonOwners≥3 ∧ x.recourseAtS ∧
    x.lender.activeRegularLending ∧ ¬x.lender.relatedBorrower ∧
    ¬x.lender.sellerOrRelated ∧ ¬x.lender.promotionFeeOrRelated) := by
 cases v <;>simp [liableAtShareholder,deemedSLiability,independent] <;>grind
end TaxLaw.BarrierLaw
