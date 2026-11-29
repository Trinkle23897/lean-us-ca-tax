import TaxLaw.CollectionOffenses
namespace TaxLaw.GoodsLaw
open Lean
structure Demands where
  incurredUseTax : Nat
  distinctRemittanceToState : Nat
  engagedOrAuthorizedAndDeemed : Bool
  conforming6203ReceiptGiven : Bool
  amountReferredTo : Nat
  vesselOrAircraftFromAnotherThroughBroker : Bool
  amountPaidToBrokerAsSalesOrUseTax : Nat
  brokerReceiptObtainedAndRetained : Bool
  amountsDisjoint : Bool
  deriving Repr,ToJson,FromJson
def provenPaid (x : Demands) :=
  if x.engagedOrAuthorizedAndDeemed && x.conforming6203ReceiptGiven then x.amountReferredTo else 0
def separateRelease (x : Demands) : VehicleFlow.Settlement :=
  ⟨x.incurredUseTax,x.distinctRemittanceToState,provenPaid x,x.vesselOrAircraftFromAnotherThroughBroker,
  x.amountPaidToBrokerAsSalesOrUseTax,x.brokerReceiptObtainedAndRetained⟩
def debts (x : Demands) :=
  if !x.amountsDisjoint then none else some (VehicleFlow.obligations (separateRelease x))
def Debtors (x : Demands) (amounts : Nat × Nat) :=
  let (buyer,broker) := amounts
  x.amountsDisjoint ∧
  (broker = if x.vesselOrAircraftFromAnotherThroughBroker then x.amountPaidToBrokerAsSalesOrUseTax else 0) ∧
    (buyer = if x.brokerReceiptObtainedAndRetained ∧ 0 < broker then 0
     else x.incurredUseTax - (x.distinctRemittanceToState+
             if x.engagedOrAuthorizedAndDeemed ∧ x.conforming6203ReceiptGiven then x.amountReferredTo else 0))
theorem who_still_owes (x : Demands) (v : Nat × Nat) :
   debts x = some v ↔ Debtors x v := by
   cases v
   simp [debts,separateRelease,VehicleFlow.obligations,VehicleFlow.brokerRelease,VehicleFlow.brokerDebt,
       provenPaid,Debtors]; grind
structure Proceeds where
  requiredTax : Nat
  otherAmountCollectedAsTax : Nat
  otherAmountReturned : Nat
  deriving Repr,ToJson,FromJson
def fromSeller (p : Proceeds) :=
   if p.otherAmountReturned ≤ p.otherAmountCollectedAsTax then
    some (VehicleFlow.debt p.requiredTax p.otherAmountCollectedAsTax p.otherAmountReturned)
   else none
theorem unreturned_excess (x : Proceeds) (v : Nat) :
    fromSeller x = some v ↔ x.requiredTax ≤ v ∧
        v+x.otherAmountReturned = x.requiredTax+x.otherAmountCollectedAsTax := by
   simp [fromSeller,VehicleFlow.debt]; omega
structure SameTax where
  saleIncludedHereToBoardSatisfaction : Bool
  possessionOrActAsLessee : Bool
  deriving Repr,ToJson,FromJson
def exemptFromUse (x : SameTax) :=
   x.saleIncludedHereToBoardSatisfaction && !x.possessionOrActAsLessee
theorem own_levy_paid (x : SameTax) (v : Bool) :
   some (exemptFromUse x) = some v ↔
    Identifies (x.saleIncludedHereToBoardSatisfaction ∧ ¬x.possessionOrActAsLessee) v := by
   apply answers; simp [exemptFromUse]
end TaxLaw.GoodsLaw
