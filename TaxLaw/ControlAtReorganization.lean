import TaxLaw.StartingYearsAndRates
import TaxLaw.PurchasedLosses
namespace TaxLaw.CompanyGroupLaw
open Lean
open Markets (Fraction)
open Reorg (Kind Plan)
deriving instance Repr,ToJson,FromJson for Plan

/-- §368(c), Rev. Rul. 59-259. The count of each nonvoting
    class matters. Total stock value is used in §1504 instead. -/
structure ReorganizationControl where
    votes : Fraction
    nonvotingByClass : List Fraction
    deriving Repr,ToJson,FromJson

def control368 (x : ReorganizationControl) : Option Bool :=
   let tests := x.votes::x.nonvotingByClass
   if tests.all Fraction.valid then some (tests.all Elections.eighty) else none

theorem every_nonvoting_class (x : ReorganizationControl) (v : Bool) :
    control368 x=some v ↔ x.votes.valid ∧ (∀ f∈x.nonvotingByClass,f.valid) ∧
    (v ↔ Enough x.votes ∧ ∀ f∈x.nonvotingByClass,Enough f) := by
  have enough (f : Fraction) : Elections.eighty f ↔ Enough f := by
    simp [Enough,Elections.eighty,Fraction.valid,and_assoc]
  simp [control368];rw [Bool.eq_iff_iff (b:=v)]
  simp [enough,and_assoc,iff_comm]

/-- Asset findings after §368(a)(2)(F)(ii)-(iv),(vii)
    look-through, exclusions, and issuer aggregation. -/
structure InvestmentParty where
   kind : Kind
   regulatedOrRealEstateTrust : Bool
   anotherInvestmentCompany : Bool
   sameOwnershipSubstantially : Bool
   totalAssets : Nat
   securities : Nat
   heldToInvest : Nat
   singleLargestIssuer : Nat
   fiveLargest : Nat
   acquiresOtherAssets : Bool
   acquiresStockB : Bool
   deriving Repr,ToJson,FromJson

def ratedAssets (x : InvestmentParty) :=
   x.totalAssets>0 && x.singleLargestIssuer≤x.fiveLargest && x.fiveLargest≤x.securities &&
   x.securities≤x.totalAssets && x.heldToInvest≤x.totalAssets

def investmentCompany (x : InvestmentParty) :=
   x.regulatedOrRealEstateTrust || (2*x.securities≥x.totalAssets && 5*x.heldToInvest≥4*x.totalAssets)

def diversifiedAssets (x : InvestmentParty) :=
   4*x.singleLargestIssuer≤x.totalAssets && 2*x.fiveLargest≤x.totalAssets

def failsInvestment (x : InvestmentParty) :=
   x.kind != .recapE && investmentCompany x && x.anotherInvestmentCompany &&
    !x.sameOwnershipSubstantially && !x.regulatedOrRealEstateTrust && !diversifiedAssets x

def investmentConsequences (x : InvestmentParty) : Option (Bool × Bool × Bool) :=
   if !ratedAssets x then none else
   let fails := failsInvestment x
   some (fails,fails && x.acquiresOtherAssets,fails && x.kind==.stockB && x.acquiresStockB)

def disqualifiedParty (x : InvestmentParty) :=
   x.kind≠.recapE ∧ x.anotherInvestmentCompany ∧ ¬x.sameOwnershipSubstantially ∧
   ¬x.regulatedOrRealEstateTrust ∧ x.totalAssets≤2*x.securities ∧
   4*x.totalAssets≤5*x.heldToInvest ∧
   (x.totalAssets<4*x.singleLargestIssuer ∨ x.totalAssets<2*x.fiveLargest)

theorem investment_exclusion_and_deemed_sale (x : InvestmentParty) (v : Bool × Bool × Bool) :
   investmentConsequences x=some v ↔ ratedAssets x ∧ (v.1 ↔ disqualifiedParty x) ∧
   (v.2.1 ↔ v.1 ∧ x.acquiresOtherAssets) ∧
   (v.2.2 ↔ v.1 ∧ x.kind=.stockB ∧ x.acquiresStockB) := by
   obtain ⟨a,b,c⟩ := v
   simp [investmentConsequences]
   rw [Bool.eq_iff_iff (b:=a),Bool.eq_iff_iff (b:=b),Bool.eq_iff_iff (b:=c)]
   have gate : failsInvestment x ↔ disqualifiedParty x := by
     simp [failsInvestment,investmentCompany,diversifiedAssets,disqualifiedParty];grind
   simp [gate];grind

def subsidiaryFunds (x : Elections.Holding) :=
   if !sharesOK x then none
   else some (2*x.votes.owned≥x.votes.total || 2*x.value.owned≥x.value.total)

theorem use_ratable_assets (x : Elections.Holding) (v : Bool) :
   subsidiaryFunds x=some v ↔ sharesOK x ∧
     (v ↔ x.votes.total≤2*x.votes.owned ∨ x.value.total≤2*x.value.owned) := by
    simp [subsidiaryFunds]
    rw [Bool.eq_iff_iff (b:=v)]
    simp [iff_comm]

def nearlyDiversified (n : Nat) : InvestmentParty :=
    ⟨.stockB,false,true,false,10000,6000,8000,n,5000,false,true⟩
end TaxLaw.CompanyGroupLaw
