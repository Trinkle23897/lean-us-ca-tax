import TaxLaw.CapitalReceipts
namespace TaxLaw.DamageLaw
open Lean
inductive Replaced where
 | taxFree305EqualRights | recap368E | successor368F | other
 deriving Repr,DecidableEq,FromJson,ToJson
-- 26 CFR 1.1244(d)-3. Qualified means c(1)(A,B) at the
-- exchange, not a finding about the receipts test at loss.
structure NewShares where
 commonSharesReceived : Nat
 exchange : Replaced
 qualifyingShares : Nat
 allShares : Nat
 qualifyingBasis : Nat
 allBasis : Nat
 deriving Repr,FromJson,ToJson
structure Divided where
 countNumerator : Nat
 countDenominator : Nat
 basisLimit358OrSeparateDividends307 : Option Nat
 includePredecessor : Bool
 deriving Repr,DecidableEq,ToJson
def replacement (x : NewShares) : Option Divided :=
 if x.exchange==.other then none
 else if x.exchange==.taxFree305EqualRights then
   if x.qualifyingShares≤x.allShares && x.allShares>0 then
     some ⟨x.commonSharesReceived*x.qualifyingShares,x.allShares,none,false⟩ else none
 else if x.qualifyingBasis≤x.allBasis && x.allBasis>0 then
   some ⟨x.commonSharesReceived*x.qualifyingBasis,x.allBasis,some x.qualifyingBasis,x.exchange==.successor368F⟩
 else none
theorem split_the_issue (x : NewShares) (v : Divided) :
 replacement x=some v ↔ v.countDenominator>0 ∧
 (v.includePredecessor ↔ x.exchange=.successor368F) ∧
 ((x.exchange=.taxFree305EqualRights ∧ x.qualifyingShares≤x.allShares ∧
    v.countNumerator=x.commonSharesReceived*x.qualifyingShares ∧ v.countDenominator=x.allShares ∧
    v.basisLimit358OrSeparateDividends307=none) ∨
 ((x.exchange=.recap368E ∨ x.exchange=.successor368F) ∧ x.qualifyingBasis≤x.allBasis ∧
    v.countNumerator=x.commonSharesReceived*x.qualifyingBasis ∧ v.countDenominator=x.allBasis ∧
    v.basisLimit358OrSeparateDividends307=some x.qualifyingBasis)) := by
 cases v;cases h:x.exchange <;>simp [replacement,h] <;>grind
def recap (c : Replaced) : NewShares := ⟨900,c,500,600,5000,7500⟩
inductive Route where
 | directOrQualifyingSuccessor
 | throughPartnership (partnerContinuouslyFromIssue : Bool)
 | distributedByPartnership | acquiredFromShareholder
 deriving Repr,DecidableEq,FromJson,ToJson
structure Ownership where
 individualNotEstateTrustOrCorporation : Bool
 recipientHeldContinuously : Bool
 domesticForCashPropertyOtherThanStockOrSecurities : Bool
 how : Route
 originalAllocableShareOfLoss : Nat
 deriving Repr,FromJson,ToJson
-- Input loss equals the actual distributive share at sale.
def holderLimit (z : Ownership × Nat) :=
 let (x,actual):=z
 if !x.individualNotEstateTrustOrCorporation || !x.recipientHeldContinuously ||
    !x.domesticForCashPropertyOtherThanStockOrSecurities then 0
 else match x.how with
 | .directOrQualifyingSuccessor=>actual
 | .throughPartnership true=>min actual x.originalAllocableShareOfLoss
 | _=>0
theorem held_by_subscriber (z : Ownership × Nat) (v : Nat) :
 some (holderLimit z)=some v ↔ v≤z.2 ∧
 (if z.1.recipientHeldContinuously ∧ z.1.individualNotEstateTrustOrCorporation ∧
     z.1.domesticForCashPropertyOtherThanStockOrSecurities then
    if z.1.how=.directOrQualifyingSuccessor then v=z.2
    else if z.1.how=.throughPartnership true then v=min z.1.originalAllocableShareOfLoss z.2 else v=0
 else v=0) := by
 rcases z with ⟨x,n⟩;cases k:x.how <;> simp [holderLimit,k] <;>grind
def holds (p : Route) : Ownership:=⟨true,true,true,p,20000⟩
end TaxLaw.DamageLaw
