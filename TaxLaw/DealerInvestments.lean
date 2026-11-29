import TaxLaw.DividingAParcel
namespace TaxLaw.AssetCharacterLaw
open Lean
/-- Days elapsed through *the close* of the identified exchange
    business day. Day 0 is acquisition. The separate option record
    is always tested on the day the option itself was acquired. -/
structure Dealer where
 securitySaleByDealer : Bool
 nationalExchangeMember : Bool
 registeredSpecialist : Bool
 meetsSEC : Bool
 designatedStockOnDuty : Bool
 firstInvestmentRecordDay : Option Nat
 earlierRegulatoryCutoffMet : Bool
 heldForCustomersAfterCutoff : Bool
 purchaseRightIdentifiedDayAcquired : Option Bool
 bank582 : Bool
 deriving Repr,FromJson,ToJson
def specialist (q : Dealer) :=
 q.nationalExchangeMember && q.registeredSpecialist && q.meetsSEC && q.designatedStockOnDuty
def timely (q : Dealer) :=
 q.firstInvestmentRecordDay.any (fun n=>if specialist q then n≤7 else n==0 && q.earlierRegulatoryCutoffMet) &&
 q.purchaseRightIdentifiedDayAcquired.getD true
def barred (q : Dealer) :=
 if q.securitySaleByDealer then
   Markets.dealerRestrictions (timely q) q.firstInvestmentRecordDay.isSome q.heldForCustomersAfterCutoff q.bank582
 else (false,false)
theorem asymmetric (q : Dealer) (v : Bool × Bool) :
 some (barred q)=some v ↔
   (v.1=true ↔ q.securitySaleByDealer ∧ (¬timely q ∨ q.heldForCustomersAfterCutoff)) ∧
   (v.2=true ↔ q.securitySaleByDealer ∧ q.firstInvestmentRecordDay.isSome ∧ ¬q.bank582) := by
 rcases v with ⟨a,b⟩
 cases t:q.securitySaleByDealer <;>simp [barred,Markets.dealerRestrictions,t] <;>grind
theorem option_gate (q : Dealer) (h:q.purchaseRightIdentifiedDayAcquired=some false) :
 timely q=false:=by simp [timely,h]
def floor (n : Nat) : Dealer := ⟨true,true,true,true,true,some n,false,false,some true,false⟩
theorem floor_specialist :
 barred (floor 7)=(false,true) ∧ barred (floor 8)=(true,true) ∧
 barred {floor 7 with purchaseRightIdentifiedDayAcquired:=some false}=(true,true) := by decide +kernel
end TaxLaw.AssetCharacterLaw
