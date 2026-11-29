import TaxLaw.FirstDividendOrBasis
namespace TaxLaw.SubSLaw
open Lean
/-- One kind of ordinary entity credit only. Input includes only
    credits still within other limits and carry periods. 'ownerPart10'
    is an independently computed personal credit, never the balance
    of an unused corporate amount. Preserve exact thirds. -/
structure CompanyCredit where
 availableCurrent : Nat
 priorCTotalInFirstSYear : Nat
 removedForRisk : Nat
 removedForPassive : Nat
 availableReducedPrior : Nat
 useLimit : Nat
 ownerPart10 : Nat
 deriving Repr,FromJson,ToJson
structure Portions where
 appliedThirds : Nat
 remainingThirds : Nat
 disallowedThirds : Nat
 sentCompanyCredit : Nat
 separatelyComputedIndividual : Nat
 deriving Repr,DecidableEq,ToJson
def notYetReduced (x : CompanyCredit) :=
 x.availableCurrent+x.priorCTotalInFirstSYear-x.removedForRisk-x.removedForPassive
def third (x : CompanyCredit) : Option Portions :=
 if x.removedForRisk+x.removedForPassive>x.availableCurrent+x.priorCTotalInFirstSYear then none
 else
  let fresh:=notYetReduced x
  let q:=fresh+3*x.availableReducedPrior
  some ⟨min q (3*x.useLimit),q-3*x.useLimit,2*fresh,0,x.ownerPart10⟩
theorem only_once (x : CompanyCredit) (v : Portions) :
 third x=some v ↔
 x.removedForRisk+x.removedForPassive≤x.availableCurrent+x.priorCTotalInFirstSYear ∧
 v.appliedThirds+v.remainingThirds+v.disallowedThirds=
     3*(notYetReduced x+x.availableReducedPrior) ∧
 v.appliedThirds≤3*x.useLimit ∧ (0<v.remainingThirds → v.appliedThirds=3*x.useLimit) ∧
 v.disallowedThirds=2*notYetReduced x ∧ v.sentCompanyCredit=0 ∧ v.separatelyComputedIndividual=x.ownerPart10 := by
 cases v
 simp only [third]
 split <;>simp_all <;>omega
def newCredits : CompanyCredit := ⟨19000,8000,1200,600,3700,5000,4900⟩
/-- §23802(f) modifications to a §24341 income figure before
    the rental restriction. §469(h) corporate participation is
    relevant to non-rental activities. §24348(a)(2) is barred. -/
structure Changes where
 baseAfterOldDeductions : Int
 depreciationAmortizationOld : Nat
 depreciationAmortizationPart10 : Nat
 badDebtReserve24348a2 : Nat
 previous24357Deduction : Nat
 afterIndividualRiskTestDeferred : Nat
 other24341Adjustments : Int
 deriving Repr,FromJson,ToJson
def changeIncome (q : Changes) :=
 let n:=q.baseAfterOldDeductions+q.depreciationAmortizationOld+q.badDebtReserve24348a2+
   q.afterIndividualRiskTestDeferred+q.other24341Adjustments-q.depreciationAmortizationPart10
 (n,n+q.previous24357Deduction)
theorem contributions_reversed (q : Changes) (v : Int × Int) :
 some (changeIncome q)=some v ↔
 v.1+q.depreciationAmortizationPart10=q.baseAfterOldDeductions+
      q.depreciationAmortizationOld+q.badDebtReserve24348a2+q.afterIndividualRiskTestDeferred+
      q.other24341Adjustments ∧ v.2-v.1=q.previous24357Deduction := by
 rcases v with ⟨a,b⟩
 simp only [changeIncome,Option.some.injEq,Prod.mk.injEq];omega
end TaxLaw.SubSLaw
