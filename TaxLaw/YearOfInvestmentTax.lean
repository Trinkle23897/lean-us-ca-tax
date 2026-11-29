import TaxLaw.GrossAndPassiveIncome
namespace TaxLaw.SubSLaw
open Lean
/-- Both the numerator and denominator are in whole-dollar units.
    Positive excess is tested before any whole-dollar tax rounding.
    §1375(b)(4) exclusions change only the investment side. -/
structure IncomeTest where
 receipt : Counted
 applicableEP : Nat
 builtInIncluded : Nat
 relatedExpenseExcludingBuiltInAnd172AndPartVIII : Nat
 taxableBefore172AndPartVIII : Int
 organization248 : Nat
 jurisdictionAndRecognitionAmountsSettled : Bool
 deriving Repr,ToJson,FromJson
def annualExcess (q : IncomeTest) : Nat × Nat × Nat :=
 let p:=q.receipt.investment-q.builtInIncluded
 let before:=(p-q.relatedExpenseExcludingBuiltInAnd172AndPartVIII)*(4*p-q.receipt.gross)
 let adjusted:=(q.taxableBefore172AndPartVIII-q.organization248).toNat
 let den:=max 1 (4*p)
 (before,min before (den*adjusted),den)
def annualBasis (x : IncomeTest) :=
 x.jurisdictionAndRecognitionAmountsSettled && x.builtInIncluded≤x.receipt.investment &&
 x.receipt.investment≤x.receipt.gross
theorem limit_before_rate (x : IncomeTest) :
 let r:=annualExcess x
 0<r.2.2 ∧ r.2.1≤r.1 ∧ r.2.1≤r.2.2*(x.taxableBefore172AndPartVIII-x.organization248).toNat ∧
 (0<r.2.1 → 4*(x.receipt.investment-x.builtInIncluded)>x.receipt.gross) := by
 simp only [annualExcess]
 generalize x.receipt.investment-x.builtInIncluded = p
 by_cases h:4*p≤x.receipt.gross
 · rw [Nat.sub_eq_zero_of_le h];simp;omega
 · omega
structure InvestmentTax where
 thisYear : IncomeTest
 federalExcessEstablished : Bool
 financial : Bool
 noEPDeterminationInGoodFaith : Bool
 distributedWithinReasonablePeriod : Bool
 competentAuthorityWaived : Bool
 permittedSection34Credit : Nat
 deriving Repr,ToJson,FromJson
def excessCharged (ca : Bool) (x : InvestmentTax) :=
 let r:=annualExcess x.thisYear
 0<x.thisYear.applicableEP && r.2.1>0 && (!ca || x.federalExcessEstablished) &&
 !(x.noEPDeterminationInGoodFaith && x.distributedWithinReasonablePeriod && x.competentAuthorityWaived)
structure ExtraIncomeTax where
 imposed : Bool
 baseNumerator : Nat
 denominator : Nat
 stateLine16 : Nat
 net : Nat
 deriving Repr,ToJson,DecidableEq
def investmentDue (ca : Bool) (x : InvestmentTax) : Option ExtraIncomeTax :=
 if annualBasis x.thisYear then
  let r:=annualExcess x.thisYear
  if excessCharged ca x then
    some ⟨true,r.2.1,r.2.2,if ca then DRD.ratio 1 r.2.2 r.1 else 0,
       DRD.ratio (SmallFirm.cRate ca x.financial) (10000*r.2.2) r.2.1-
         (if ca then 0 else x.permittedSection34Credit)⟩
  else some ⟨false,0,1,0,0⟩
 else none
def ExtraDue (ca : Bool) (x : InvestmentTax) (v : ExtraIncomeTax) :=
 let r:=annualExcess x.thisYear
 annualBasis x.thisYear ∧
 (v.imposed=true ↔ 0<x.thisYear.applicableEP ∧ 0<r.2.1 ∧ (ca → x.federalExcessEstablished) ∧
   ¬(x.noEPDeterminationInGoodFaith ∧ x.distributedWithinReasonablePeriod ∧ x.competentAuthorityWaived)) ∧
 (if v.imposed then v.baseNumerator=r.2.1 ∧ v.denominator=r.2.2 ∧
    v.stateLine16=(if ca then DRD.ratio 1 v.denominator r.1 else 0) ∧
    v.net=DRD.ratio (SmallFirm.cRate ca x.financial) (10000*v.denominator) v.baseNumerator-
            (if ca then 0 else x.permittedSection34Credit)
  else v.baseNumerator=0 ∧ v.denominator=1 ∧ v.stateLine16=0 ∧ v.net=0)
theorem one_year_tax (ca : Bool) (x : InvestmentTax) (v : ExtraIncomeTax) :
 investmentDue ca x=some v ↔ ExtraDue ca x v := by
 rcases v with ⟨a,b,d,s,n⟩
 cases h:annualBasis x.thisYear <;>cases g:excessCharged ca x <;>cases a <;>
  simp_all [investmentDue,ExtraDue] <;> simp [excessCharged] at g <;>grind
def onIncome (gate : Bool) : InvestmentTax :=
 ⟨⟨⟨200000,105000⟩,39000,5000,20000,18000,3000,true⟩,gate,false,true,true,false,500⟩
end TaxLaw.SubSLaw
