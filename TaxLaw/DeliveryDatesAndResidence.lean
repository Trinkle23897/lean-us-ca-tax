import TaxLaw.ResaleStockAndFuel
import TaxLaw.Imported
namespace TaxLaw.RetailTransactionsLaw
open Lean
open SalesAct

/-- An electronic fee under the older rule is the *covered*
    electronic waste recycling fee. Test other Part 30 authority
    separately for a charge outside that older enumerated class. -/
def priorCharge (q : FeeScope × Bool) :=
    if q.1.eventDay.valid2025 && q.1.eventDay.stamp<20250627 &&
        (q.1.fee != .electronics || q.2) then
       some (q.1.relatedUnder267bAndRegulations,Shops.withinFee q.1.fee)
    else none

theorem old_fee_until_change (q : FeeScope × Bool) (v : Bool × Bool) :
    priorCharge q=some v ↔
     q.1.eventDay.valid2025 ∧ q.1.eventDay.stamp<20250627 ∧
     (q.1.fee = .electronics → q.2) ∧
     v=(q.1.relatedUnder267bAndRegulations,Shops.withinFee q.1.fee) := by
    simp [priorCharge];grind

/-- Vintage of the rule for the supplied 2025/26 event. The
    pre-amendment §6247 requires a finding of residency under
    then applicable law. It has no express §6248 cross-reference. -/
def amendedDate (amended : Bool) (d : California.Date) :=
    d.valid && d.stamp≥20250101 && d.stamp≤20261231 && (decide (d.stamp≥20260930) == amended)

def carriedIn (tangibleAndShippedOrBroughtByBuyer : Bool) :=
    if tangibleAndShippedOrBroughtByBuyer then some 19350701 else none

theorem presume_retail_purchase_for_california_use (x : Bool) (v : Option Nat) :
    some (carriedIn x)=some v ↔ (x ∧ v=some 19350701) ∨ (¬x ∧ v=none) := by
    cases x <;> simp [carriedIn,eq_comm]

theorem resident_entity_or_shell (amended : Bool) (s : Residence) (v : Bool) :
    some (deemedResident amended s)=some v ↔
     (v ↔ s.residentGiven516 ∨
       ((s.kind = .closeCorpOrLLC ∨ (amended ∧ s.kind = .partnershipLPOrLLP)) ∧
         (s.residentInterestBps≥5000 ∨ (amended ∧ s.shellPurposeFound ∧
            (s.residentInterestBps>0 ∨ s.anyResidentBeneficialOwner))))) := by
    simp [deemedResident];grind

structure OutsideDelivery where
   deliveryDay : California.Date
   deliveredOutside : Bool
   purchaser : Residence
   residentUnderOldRule : Bool
   retailerKnew : Bool
   signedStatementDesignatingNonCAPointsRetained : Bool
   otherSatisfactoryEvidence : Bool
   deriving Repr,ToJson,FromJson

def validDelivery (after : Bool) (x : OutsideDelivery) :=
    amendedDate after x.deliveryDay && x.purchaser.residentInterestBps≤10000

def knownResident (after : Bool) (x : OutsideDelivery) :=
    x.deliveredOutside && x.retailerKnew &&
       (if after then deemedResident true x.purchaser else x.residentUnderOldRule)

def deliveryProof (x : OutsideDelivery) :=
   x.signedStatementDesignatingNonCAPointsRetained || x.otherSatisfactoryEvidence

def destination (after : Bool) (x : OutsideDelivery) : Option Presumption :=
    if !validDelivery after x then none else
    if !knownResident after x then some .noPresumption else
    if deliveryProof x then some .rebutted else some .presumed

theorem presumption_on_outside_delivery (after : Bool) (x : OutsideDelivery) (v : Presumption) :
   destination after x=some v ↔
     validDelivery after x ∧
      ((¬knownResident after x ∧ v = .noPresumption) ∨
       (knownResident after x ∧
        ((deliveryProof x ∧ v = .rebutted) ∨ (¬deliveryProof x ∧ v = .presumed)))) := by
   simp [destination];grind

def buyerPartnership : Residence := ⟨.partnershipLPOrLLP,false,5000,false,false⟩
def atWarehouse (amended : Bool) : OutsideDelivery :=
    ⟨⟨2026,9,if amended then 30 else 29⟩,true,buyerPartnership,false,true,false,false⟩
end TaxLaw.RetailTransactionsLaw
