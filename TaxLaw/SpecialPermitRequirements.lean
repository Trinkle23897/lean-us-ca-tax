import TaxLaw.TemporaryRetailEvents
namespace TaxLaw.RetailTransactionsLaw
open Lean
open Permits
open California (Date)

structure TruckSupply where
    sales : Trucks

    writtenNoticeToReportMissingProof : Bool
    deriving Repr,ToJson,FromJson

structure TruckDuties where
    mustReportAndPayAsRetailSale : Bool
    truckRemainsObligatedAsSeller : Bool
    obtainEvidence : Bool
    submitPurchaserListBy : Option Nat
    promptlyNotifyIfMissing : Bool
    maximumPenaltyDollars : Nat
    agencyMayRelievePenalty : Bool
    deriving Repr,ToJson,DecidableEq

/-- 'actualFailures' counts violations of valid written demands.
    Here the Trucks writing flag means a written demand to obtain permit evidence. -/
def caterer (x : TruckSupply) :=
    let p := x.sales
    if !p.sellsToCateringOperator then none else
    some (TruckDuties.mk (!p.validPermit) true
      (p.resalesFromVendorFacility114295 && p.writtenProofOrReportRequired)
      ((nextList p.previousListings p.writtenListing).map Date.stamp)
      (x.writtenNoticeToReportMissingProof && p.newlyPurchasingNoProofWithin30)
      (500*p.actualFailures) p.perjuryStatementAndCauseCareNoWillfulNeglect)

theorem purchaser_and_supplier_duties (x : TruckSupply) (v : TruckDuties) :
    caterer x=some v ↔
     let p := x.sales
     p.sellsToCateringOperator ∧ (v.mustReportAndPayAsRetailSale ↔ ¬p.validPermit) ∧
     v.truckRemainsObligatedAsSeller ∧
     (v.obtainEvidence ↔ p.resalesFromVendorFacility114295 ∧ p.writtenProofOrReportRequired) ∧
     v.submitPurchaserListBy=(nextList p.previousListings p.writtenListing).map Date.stamp ∧
     (v.promptlyNotifyIfMissing ↔ x.writtenNoticeToReportMissingProof ∧ p.newlyPurchasingNoProofWithin30) ∧
     v.maximumPenaltyDollars=500*p.actualFailures ∧
     v.agencyMayRelievePenalty=p.perjuryStatementAndCauseCareNoWillfulNeglect := by
    cases v; simp [caterer];grind

def waivedForFeed (x : Feed) :=
    x.exempt6358b && !x.otherTaxableRetail &&
      (!x.hayGrower || x.onlyBeefFeedlotsOrDairies || x.exclusivelyFarmerOwnedCoop)

theorem hay_grower_limits (x : Feed) (v : Bool) :
    some (waivedForFeed x)=some v ↔
     (v ↔ x.exempt6358b ∧ ¬x.otherTaxableRetail ∧
        (x.hayGrower → x.onlyBeefFeedlotsOrDairies ∨ x.exclusivelyFarmerOwnedCoop)) := by
    simp [waivedForFeed];grind

def flowers (f : Flowers) :=
    if f.retailFlowerPlantOrSimilar && !f.growerOwnProducts then
       (if f.noPermitAtStart then 500 else 0, f.withoutStructureOrShop)
    else (0,false)

theorem florist_penalty_and_copy_at_each_site (s : Flowers) (r : Nat × Bool) :
    some (flowers s)=some r ↔
      let florist := s.retailFlowerPlantOrSimilar ∧ ¬s.growerOwnProducts
      r.1=(if florist ∧ s.noPermitAtStart then 500 else 0) ∧
      (r.2 ↔ florist ∧ s.withoutStructureOrShop) := by
    cases r; simp [flowers];grind

def supplier (earlier : Nat) : TruckSupply :=
    ⟨⟨true,true,true,true,earlier,some ⟨2025,4,1⟩,false,1,true⟩,true⟩
end TaxLaw.RetailTransactionsLaw
