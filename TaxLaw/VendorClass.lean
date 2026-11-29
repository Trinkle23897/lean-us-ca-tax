import TaxLaw.RetailCapacity
namespace TaxLaw.GoodsLaw
open Lean
structure Occupation where
   actor : Person
   engagedInOrCausedByActor : Bool
   directOrIndirectGainBenefitAdvantage : Bool
   sells : Bool
   object : Object
   kindWouldBeIncludedIfRetailed : Bool
   soldRetailOrSuitable : Bool
   deriving Repr,ToJson,FromJson
def business (p : Occupation) :=
   recognized p.actor && p.engagedInOrCausedByActor && p.directOrIndirectGainBenefitAdvantage
def commercial (p : Occupation) := p.actor ≠ .residual false ∧ p.engagedInOrCausedByActor ∧
   p.directOrIndirectGainBenefitAdvantage
def seller (p : Occupation) := business p && p.sells && tangible p.object && p.kindWouldBeIncludedIfRetailed
theorem indirect_advantage (p : Occupation) (v : Bool) :
    some (business p) = some v ↔ Identifies (commercial p) v :=
   answers _ _ _ (by simp [business,commercial,recognized,and_assoc])
theorem never_retailed (p : Occupation) (v : Bool) :
   some (seller p) = some v ↔ Identifies
       (commercial p ∧ p.sells ∧ tangible p.object ∧ p.kindWouldBeIncludedIfRetailed) v := by
  apply answers; simp [seller,business,commercial,recognized,and_assoc]
theorem no_suitability_test (p : Occupation) : seller {p with soldRetailOrSuitable := false} = seller p := rfl
deriving instance Repr,ToJson,FromJson for Shops.Seller
inductive Account where
   | noRetailerHere | sellerAuctioneerOrRaceOrganizer | designatedPrincipal
   | publisherOrDistributorNotCarrier (taxBase : Nat)
   deriving Repr,DecidableEq,ToJson
def ordinaryRetail (s : Shops.Seller) :=
   s.sellerMakingRetail || s.auctionRetailOrBusinessSalesForUse || s.raceMeetingForClaimedHorse
def sellerOrder (x : Shops.Seller) : Account :=
   if x.carrierForNewspaper then .publisherOrDistributorNotCarrier x.priceToConsumer
   else if x.departmentRegardsPrincipalAsRetailer then .designatedPrincipal
   else if ordinaryRetail x then .sellerAuctioneerOrRaceOrganizer else .noRetailerHere
def Retailer (s : Shops.Seller) : Account → Prop
  | .publisherOrDistributorNotCarrier n => s.carrierForNewspaper ∧ n = s.priceToConsumer
  | .designatedPrincipal => ¬s.carrierForNewspaper ∧ s.departmentRegardsPrincipalAsRetailer
  | .sellerAuctioneerOrRaceOrganizer => ¬s.carrierForNewspaper ∧ ¬s.departmentRegardsPrincipalAsRetailer ∧
     (s.sellerMakingRetail ∨ s.auctionRetailOrBusinessSalesForUse ∨ s.raceMeetingForClaimedHorse)
  | .noRetailerHere => ¬(s.carrierForNewspaper ∨ s.departmentRegardsPrincipalAsRetailer ∨
                    s.sellerMakingRetail ∨ s.auctionRetailOrBusinessSalesForUse ∨ s.raceMeetingForClaimedHorse)
theorem identity_before_amount (x : Shops.Seller) (o : Account) :
    some (sellerOrder x) = some o ↔ Retailer x o := by
    cases o <;> unfold sellerOrder Retailer ordinaryRetail <;> grind
-- Section 6019. Windows over transaction dates preserve multiple
-- sales on one day. Capacity includes a receiver, assignee or trustee.
def listedPersons : List Person := [.individual,.firm,.partnership,.venture,.trust,
     .businessTrust,.syndicate,.association,.corporation]
structure SalesYear where
   actorInIndividualOrEntityCapacity : Person
   ownRetailDays : List California.Date
   retailAsFiduciary : List California.Date
   allDistinctRetailTransactionsInPeriodReviewed : Bool
   deriving Repr,ToJson,FromJson
def saleDays (x : SalesYear) := x.ownRetailDays ++ x.retailAsFiduciary
def countWindow (x : SalesYear) (a : California.Date) :=
    ((saleDays x).filter fun d => a.stamp ≤ d.stamp && d.stamp < (Procedure.months a 12).stamp).length
def many (x : SalesYear) := x.actorInIndividualOrEntityCapacity ∈ listedPersons ∧
       ∃ d ∈ saleDays x, countWindow x d ≥ 3
def salesRoll (x : SalesYear) :=
   x.allDistinctRetailTransactionsInPeriodReviewed &&
    (saleDays x).all (fun d => d.valid && (ISO.afterMonths d 12).valid)
def frequent (x : SalesYear) : Option Bool :=
   if salesRoll x then some (listedPersons.contains x.actorInIndividualOrEntityCapacity &&
      (saleDays x).any (fun d => 2 < countWindow x d)) else none
theorem more_than_two (x : SalesYear) (v : Bool) :
   frequent x = some v ↔ salesRoll x ∧ Identifies (many x) v := by
    have a : (listedPersons.contains x.actorInIndividualOrEntityCapacity &&
       (saleDays x).any fun d => 2 < countWindow x d) ↔ many x := by simp [many,Nat.lt_iff_add_one_le]
    simp only [frequent,Identifies,←a];grind
end TaxLaw.GoodsLaw
