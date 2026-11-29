import TaxLaw.HousingAgreement
namespace TaxLaw.FinancingLaw
open Lean
structure Trade where
 preliminaryYear : Nat
 electedInApplication : Bool
 electedInPrescribedMannerBeforeFinalAllocation : Bool
 validRevocation : Bool
 finalAllocationMade : Bool
 anyPreviousRevocation : Bool
 available : Nat
 offered : Nat
 consideration : Nat
 allBuyersUnrelated : Bool
 allowedOnAnySellersReturn : Bool
 transactionComplete : Bool
 daysUntilCompleteReport? : Option Nat
 deriving Repr,ToJson,FromJson
structure CreditSale where
 electionFrozen : Bool
 oldLawRevocationAvailable : Bool
 saleAuthorized : Bool
 soldWithSellerOnlyLiabilityAndBuyerUse : Nat
 sellerTimelyAndComplete : Bool
 committeeAnnualListing : Bool
 deriving DecidableEq,Repr,ToJson
def allowedTrade (earlier : Bool) (x : Trade) :=
 Incentives.sellable x.preliminaryYear
   ((if earlier then x.electedInApplication else x.electedInPrescribedMannerBeforeFinalAllocation) &&
     !x.validRevocation) x.allBuyersUnrelated x.allowedOnAnySellersReturn x.available x.offered x.consideration
theorem market_floor (earlier : Bool) (x : Trade) :
 allowedTrade earlier x ↔ x.preliminaryYear≥2016 ∧
 (if earlier then x.electedInApplication=true else x.electedInPrescribedMannerBeforeFinalAllocation=true) ∧
 ¬x.validRevocation ∧ x.allBuyersUnrelated ∧ ¬x.allowedOnAnySellersReturn ∧
 0<x.offered ∧ x.offered≤x.available ∧ 100*x.consideration≥80*x.offered := by
 cases earlier <;>simp [allowedTrade,Incentives.sellable] <;>grind
-- If an unauthorized transaction already occurred the legal consequences
-- require separate review. §12206 lacks the others' express double-sale bar.
def tradeReport (arg : Bool × Bool) (x : Trade) : Option CreditSale :=
 let ok:=allowedTrade arg.1 x
 if (arg.2 && x.allowedOnAnySellersReturn) || (x.transactionComplete && !ok) then none
 else some ⟨x.finalAllocationMade,
        arg.1 && x.preliminaryYear≥2016 && x.electedInApplication && !x.validRevocation &&
           !x.finalAllocationMade && !x.anyPreviousRevocation,ok,
        if x.transactionComplete then x.offered else 0,
        x.transactionComplete && x.daysUntilCompleteReport?.any (· ≤10),x.transactionComplete⟩
theorem retained_and_transferred (arg : Bool × Bool) (x : Trade) (v : CreditSale) :
 tradeReport arg x=some v ↔
 (arg.2 → ¬x.allowedOnAnySellersReturn) ∧ (x.transactionComplete → allowedTrade arg.1 x) ∧
 v.electionFrozen=x.finalAllocationMade ∧ v.saleAuthorized=allowedTrade arg.1 x ∧
 (v.oldLawRevocationAvailable ↔ arg.1 ∧ x.electedInApplication ∧ x.preliminaryYear≥2016 ∧
  ¬x.finalAllocationMade ∧ ¬x.anyPreviousRevocation ∧ ¬x.validRevocation) ∧
 v.committeeAnnualListing=x.transactionComplete ∧
 v.soldWithSellerOnlyLiabilityAndBuyerUse=(if x.transactionComplete then x.offered else 0) ∧
 (v.sellerTimelyAndComplete ↔ x.transactionComplete ∧ ∃ n, x.daysUntilCompleteReport?=some n ∧ n≤10) := by
 rcases v with ⟨a,b,c,d,e,f⟩;cases k:x.daysUntilCompleteReport? <;>
   simp [tradeReport,k,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer e] <;>grind
def tradeExample (price : Nat) : Trade :=
 ⟨2025,false,true,false,true,false,50000,40000,price,true,false,false,none⟩

structure Affiliate where
 annualAllowed : Nat
 assignment : Nat
 recipientsAllRelatedAtYearEndUsing1993TestEntireVotingCommon : Bool
 tryingToChangeElectionForSameYear : Bool
 changingForLaterYear : Bool
 bothSidesExpressOnEachReturn : Bool
 deriving Repr,ToJson,FromJson
def affiliateShare (x : Affiliate) : Option (Nat × Nat) :=
 if x.recipientsAllRelatedAtYearEndUsing1993TestEntireVotingCommon && !x.tryingToChangeElectionForSameYear &&
    (!x.changingForLaterYear || x.bothSidesExpressOnEachReturn) && x.assignment≤x.annualAllowed then
 some (x.annualAllowed-x.assignment,x.assignment) else none
theorem annual_election (x : Affiliate) (v : Nat × Nat) :
 affiliateShare x=some v ↔ x.recipientsAllRelatedAtYearEndUsing1993TestEntireVotingCommon ∧
 ¬x.tryingToChangeElectionForSameYear ∧ (x.changingForLaterYear → x.bothSidesExpressOnEachReturn) ∧
 v.1+v.2=x.annualAllowed ∧ v.2=x.assignment := by cases v; simp [affiliateShare];grind
-- Tax input is after any separate competing-credit restrictions.
def carryState (x : Nat × Nat) := (min x.1 x.2,x.1-x.2)
theorem exceeds_appropriate_tax (x : Nat × Nat) (v : Nat × Nat) :
 some (carryState x)=some v ↔ v.1+v.2=x.1 ∧ v.1≤x.2 ∧ (v.2>0 → v.1=x.2) := by
 cases v;simp [carryState];omega
end TaxLaw.FinancingLaw
