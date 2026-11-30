import TaxLaw.RetailCooperativeReturns
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)

structure Producer where
   farmFruitOrSimilarOrganizedOperatedInPartCooperativelyOrMutually : Bool
   marketsAndReturnsByQuantityOrValueNetNecessaryCosts : Bool
   procuresOrMakesAtCostPlusNecessaryExpenses : Bool
   activeMemberAndNonprofitNonmemberIncome : Nat
   membersAllocatedOutsideThatIncome : Nat
   cashPropertyOrDisclosedDollarAmount : Bool
   earnedByYearEnd : Bool
   allocated : Date
   deriving Repr,ToJson,FromJson

/-- One nonduplicative allocation under §24404 for calendar 2025.
    Net market costs can include a reasonable reserve. -/
def farmDistribution (x : Producer) : Option Nat :=
    if !x.allocated.valid then none else
    if !(x.farmFruitOrSimilarOrganizedOperatedInPartCooperativelyOrMutually &&
        (x.marketsAndReturnsByQuantityOrValueNetNecessaryCosts ||
         x.procuresOrMakesAtCostPlusNecessaryExpenses)) then some 0 else
    let current := x.allocated.stamp≥20250101 && x.allocated.stamp≤20251231
    let later := x.earnedByYearEnd && x.allocated.stamp>20251231 && x.allocated.stamp≤20260915
    some (x.activeMemberAndNonprofitNonmemberIncome+
       if x.cashPropertyOrDisclosedDollarAmount && (current || later) then
           x.membersAllocatedOutsideThatIncome else 0)

def producing (x : Producer) :=
    x.farmFruitOrSimilarOrganizedOperatedInPartCooperativelyOrMutually ∧
       (x.procuresOrMakesAtCostPlusNecessaryExpenses ∨ x.marketsAndReturnsByQuantityOrValueNetNecessaryCosts)
    deriving Decidable

def earnedAllocation (x : Producer) :=
    x.cashPropertyOrDisclosedDollarAmount ∧ 20250101≤x.allocated.stamp ∧ x.allocated.stamp≤20260915 ∧
       (20251231<x.allocated.stamp → x.earnedByYearEnd)
    deriving Decidable

theorem marketing_or_procurement (x : Producer) (v : Nat) :
    farmDistribution x=some v ↔ x.allocated.valid ∧
     v=(if producing x then x.activeMemberAndNonprofitNonmemberIncome+
      (if earnedAllocation x then x.membersAllocatedOutsideThatIncome else 0) else 0) := by
    simp [farmDistribution,producing,earnedAllocation];grind

structure OtherMutual where
   otherAssociationOrganizedOperatingAsCooperativeOrMutual : Bool
   products : PrincipalSales
   businessWithMembers : Nat
   nonprofitBusinessWithOthers : Nat
   memberCreditUnionReciprocalIncome : Nat
   creditUnion : Bool
   capital14400a : Nat
   loanedToMembers : Nat
   investment : Nat
   permittedFinancialCodeSection : String
   additionalInvestmentIncome : Nat
   deriving Repr,ToJson,FromJson

def creditUnionSections := ["14406","14652","14653","14653.5","14654","14655","14656"]

/-- Use a separately attributed investment tranche and the
    section actually permitting this investment. Income amounts
    include operations by agents and do not overlap. -/
def forMembers (x : OtherMutual) :=
    if !x.otherAssociationOrganizedOperatingAsCooperativeOrMutual || consumerMarket x.products then 0 else
    x.businessWithMembers+x.nonprofitBusinessWithOthers+x.memberCreditUnionReciprocalIncome+
    (if x.creditUnion && x.investment>0 && x.investment≤x.capital14400a-x.loanedToMembers &&
        creditUnionSections.contains x.permittedFinancialCodeSection then x.additionalInvestmentIncome else 0)

def creditedSavings (x : OtherMutual) :=
    x.creditUnion ∧ x.permittedFinancialCodeSection∈creditUnionSections ∧ x.investment>0 ∧
      x.investment+x.loanedToMembers≤x.capital14400a
    deriving Decidable

theorem credit_union_and_sales (x : OtherMutual) (v : Nat) :
    some (forMembers x)=some v ↔
      v=(if x.otherAssociationOrganizedOperatingAsCooperativeOrMutual ∧ ¬consumerMarket x.products then
         x.memberCreditUnionReciprocalIncome+x.businessWithMembers+x.nonprofitBusinessWithOthers+
           (if creditedSavings x then x.additionalInvestmentIncome else 0) else 0) := by
    simp [forMembers,creditedSavings];grind

def farmAllocation (day : Nat) : Producer :=
    ⟨true,false,true,14000,6000,true,true,⟨2026,9,day⟩⟩

def unionExample : OtherMutual :=
    ⟨true,.noneOrIrregular,40000,0,1200,true,700000,600000,100000,"14653.5",3500⟩
end TaxLaw.CompanyGroupLaw
