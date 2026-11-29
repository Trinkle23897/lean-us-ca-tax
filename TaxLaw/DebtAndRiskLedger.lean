import TaxLaw.RentalIncomeReturn
import TaxLaw.RiskCredit
import TaxLaw.RelatedLoss
namespace TaxLaw.BarrierLaw
open Lean
open Passive
def theLoss (v : Limited) (x : OwnerYear) : Nat := (x.riskHeld-v.afterBasis).toNat
def LimitsWithRecovery (x : OwnerYear) (v : Limited) :=
 let effect:=v.includeNowAndDeductNext
 v.basisSuspended = basisLoss x - x.basisRoom.getD (basisLoss x) ∧
 v.afterBasis = x.currentNet-x.basisHeld+v.basisSuspended ∧
 v.riskBefore = x.moneyAndAdjustedPropertyNetAtStart + x.otherRiskIncrease +
    (x.newFunds.map borrowed).sum-x.removedOrShielded ∧
 v.afterRisk = v.afterBasis-x.riskHeld+v.riskSuspended ∧
 v.riskEndBeforeRecapture = v.riskBefore+v.afterRisk ∧
 ((¬x.riskTestApplies ∧ v.riskSuspended=0 ∧ effect=0) ∨
  (x.riskTestApplies ∧ v.riskSuspended=theLoss v x-v.riskBefore.toNat ∧
   effect=min (x.relevantPriorRiskReduction-x.previousRecapture)
              (-v.riskEndBeforeRecapture-x.negativeFloor1978).toNat))
theorem all_balances (x : OwnerYear) : LimitsWithRecovery x (limit x) := by
 have a:=(risk_reconciliation x).1
 have b : (limit x).afterBasis = x.currentNet-x.basisHeld+(limit x).basisSuspended := by
  simp only [limit,untested,basisLoss,fromBasis];omega
 refine ⟨?_,b,rfl,by omega,rfl,?_⟩
 · simp only [limit,fromBasis];omega
 · cases h:x.riskTestApplies
   · left;simp [limit,h]
   · right;simp [theLoss,limit,h,recaptured,Nat.min_comm];omega
theorem current_and_next (x : OwnerYear) (v : Limited) :
 some (limit x)=some v ↔ LimitsWithRecovery x v := by
 have t:=all_balances x
 constructor
 · intro e;cases Option.some.inj e;exact t
 · intro h
   generalize limit x=w at *
   cases v;cases w
   dsimp only [LimitsWithRecovery,theLoss] at h t
   grind

def withdrawal (amount : Nat) : OwnerYear :=
 {normal (-18000) with
   basisRoom:=some 9000,riskHeld:=1000,
   moneyAndAdjustedPropertyNetAtStart:=3000,removedOrShielded:=amount,
   relevantPriorRiskReduction:=5000,previousRecapture:=1200}
/-- Reg. 1.465-8. Other activities enter the interested-party
    test only for amounts borrowed after May 3, 2004. For most
    eligible commercial realty loans the same date removes that
    exclusion, even if the loan is recourse. -/
structure Debt where
 draw : California.Date
 listedActivity465c1 : Bool
 interestApartFromCreditorOrLenderShareholderOnly : Bool
 relatedToInterestedPartyOtherThanTaxpayer : Bool
 otherRegulatoryException : Bool
 share : Borrowing
 deriving Repr,ToJson,FromJson
def tested (x : Debt) :=
 let newer:=decide (20040503<x.draw.stamp)
 let wouldQualify:=nonrecourse {x.share with nonrecourseOrRegulatoryException:=true}
 let refused:=adverseLender (x.listedActivity465c1 || newer)
   (x.interestApartFromCreditorOrLenderShareholderOnly || x.relatedToInterestedPartyOtherThanTaxpayer)
   (x.otherRegulatoryException || (newer && wouldQualify))
 {x.share with prohibitedInterestLenderAfterExceptions:=refused}
def principal (x : Debt) :=
 if x.draw.valid && x.draw.year≤2025 then some (borrowed (tested x)) else none
def AmountExposed (x : Debt) (n : Nat) :=
 let p:=x.share
 let later:=20040503<x.draw.stamp
 let eligible:=nonrecourse {p with nonrecourseOrRegulatoryException:=true}
 let bar:=(x.listedActivity465c1 ∨ later) ∧
    (x.interestApartFromCreditorOrLenderShareholderOnly ∨ x.relatedToInterestedPartyOtherThanTaxpayer) ∧
    ¬x.otherRegulatoryException ∧ ¬(later ∧ eligible)
 x.draw.valid ∧ x.draw.year≤2025 ∧
 (nonrecourse p → n=p.amountForActivity) ∧ (¬nonrecourse p → bar → n=0) ∧
 (¬nonrecourse p → ¬bar →
  n=min (p.personalLiability+collateral p) p.amountForActivity-p.protectedAgainstLoss)
theorem lender_overrides (x : Debt) (n : Nat) : principal x=some n ↔ AmountExposed x n := by
 have a:nonrecourse (tested x)=nonrecourse x.share:=rfl
 have b:collateral (tested x)=collateral x.share:=rfl
 simp only [principal,borrowed,a,b]
 simp [AmountExposed,tested,adverseLender];grind
def sellerNote (day : Nat) : Debt :=
 ⟨⟨2004,5,day⟩,false,true,false,false,
   ⟨100000,true,true,false,false,⟨false,true,true,true,true,false⟩,
    80000,0,false,false,0⟩⟩
end TaxLaw.BarrierLaw
