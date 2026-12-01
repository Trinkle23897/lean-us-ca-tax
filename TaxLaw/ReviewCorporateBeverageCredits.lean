import TaxLaw.ReviewEvidence
import TaxLaw.ThreeBeverageLevies

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open BusinessCreditsLaw (DrinkTaxReturn priceDrinks orchardTax brewDuty chargedDrink)
open DrinkTaxes (isWine countIn)

/-- The written transfer notice at taxable removal follows 27 CFR
    24.278(b)(2)(iv)(A)-(D), as applied to current tiers by TTB TR-W7. -/
structure CreditTransfer where
  bondedAndTransfereeOwesTax : Bool
  producerRetainsTitle : Bool
  deliveredInWritingAtRemoval : Bool
  bothNames : Bool
  quantityAndClass : Bool
  dateOfRemoval : Bool
  producerEligibilityAndCreditRate : Bool
  deriving Repr, ToJson, FromJson

def transferableWine (e : CreditTransfer) :=
  e.bondedAndTransfereeOwesTax && e.producerRetainsTitle && e.deliveredInWritingAtRemoval &&
    e.bothNames && e.quantityAndClass && e.dateOfRemoval && e.producerEligibilityAndCreditRate

structure WineRemovals where
  lot : DrinkTaxReturn
  priorProducerAndGroupGallons : Option (List Nat)
  /-- None denotes direct removal by the producer. -/
  transferee : Option CreditTransfer
  deriving Repr, ToJson, FromJson

def domesticWineAccount (q : WineRemovals) : Option BusinessCreditsLaw.DrinkAccount := do
  guard (!q.lot.foreign && isWine (chargedDrink q.lot).kind)
  let prior ← q.priorProducerAndGroupGallons
  priceDrinks {q.lot with
    qualifiedProducer := q.lot.qualifiedProducer && q.transferee.isNone
    authorizedBondedTransfereeProducerTitle := q.lot.qualifiedProducer && q.transferee.any transferableWine
    shipment := {q.lot.shipment with statutoryUnitsConsumedBefore := prior.sum}}

def wineCreditRecords (q : WineRemovals) : List (Norm Effect) :=
  let applies := !q.lot.foreign && isWine (chargedDrink q.lot).kind
  let bill := domesticWineAccount q
  let receives := q.transferee.isSome
  let benefit : Nat := (bill.map (·.effectiveCraftBenefitCents)).getD 0
  [clause True False (.right "Treasury may regulate calculation of the wine credit."),
   clause q.lot.foreign False (.reference "US:5041/c/6/A"),
   clause (applies && receives) False
     (.duty "Keep dated written credit information identifying both parties, tax class, quantity, producer eligibility and rate."),
   clause (applies && receives && !q.transferee.any transferableWine) False
     (.barred "Claiming a transferred credit without title, tax liability and documentation."),
   clause (applies && bill.isNone) False (.missing "Producer's aggregate prior removals and valid wine tax class."),
   clause (benefit > 0) False (.duty "Charge the producer's annual quantity limit including all applicable wine classes and group removals."),
   clause bill.isSome False (.units "producer credit cents" (if receives then 0 else benefit)),
   clause bill.isSome False (.units "transferee credit cents" (if receives then benefit else 0)),
   clause bill.isSome False (.units "excise tax after credit in cents" ((bill.map (·.netBeforeInterestCents)).getD 0))]

def domesticOrchard : WineRemovals := ⟨orchardTax,some [],none⟩
def completeTransfer : CreditTransfer := ⟨true,true,true,true,true,true,true⟩
def wineRecordCredit : Rule := rule wineCreditRecords domesticOrchard

theorem wine_credit_follows_producer :
    let t := {domesticOrchard with transferee := some completeTransfer}
    (domesticWineAccount t).map (·.effectiveCraftBenefitCents) = some 6200 ∧
    (domesticWineAccount {t with priorProducerAndGroupGallons := some [10000,20000]}).map (·.effectiveCraftBenefitCents) = some 5600 ∧
    (domesticWineAccount {t with priorProducerAndGroupGallons := some [750000]}).map (·.effectiveCraftBenefitCents) = some 0 ∧
    (domesticWineAccount {t with transferee := some {completeTransfer with producerRetainsTitle := false}}).map
        (·.effectiveCraftBenefitCents) = some 0 ∧
    domesticWineAccount {t with priorProducerAndGroupGallons := none} = none := by decide +kernel

structure BeerRemovals where
  lot : DrinkTaxReturn
  /-- Group includes common ownership and required single-taxpayer arrangements. -/
  combinedProductionBarrels : Option (List Nat)
  localSmallQuota : Nat
  otherSmallQuotas : List Nat
  localReducedQuota : Nat
  otherReducedQuotas : List Nat
  deriving Repr, ToJson, FromJson

def beerAtReducedRate (q : BeerRemovals) : Option (Nat × Nat) := do
  let s := chargedDrink q.lot
  guard (!q.lot.foreign && s.kind == .beer && (priceDrinks q.lot).isSome)
  if s.reduction == .none then return (0,0)
  let production ← q.combinedProductionBarrels
  guard (!production.isEmpty && q.localSmallQuota + q.otherSmallQuotas.sum ≤ 60000 &&
    q.localReducedQuota + q.otherReducedQuotas.sum ≤ 6000000 &&
    q.localSmallQuota ≤ q.localReducedQuota)
  let used := s.statutoryUnitsConsumedBefore*31
  let lower := countIn used s.wineGallons (31*q.localReducedQuota)
  let small := if production.sum > 2000000 then 0 else countIn used lower (31*q.localSmallQuota)
  return (small,lower-small)

def beerRemovalCents31 (q : BeerRemovals) : Option Nat := do
  let (small,reduced) ← beerAtReducedRate q
  let ordinary := (chargedDrink q.lot).wineGallons - small - reduced
  return 350*small+1600*reduced+1800*ordinary

def groupBeerLimit (q : BeerRemovals) : List (Norm Effect) :=
  let domestic := !q.lot.foreign && (chargedDrink q.lot).kind == .beer
  let taxes := beerRemovalCents31 q
  let amounts := beerAtReducedRate q
  let production := q.combinedProductionBarrels.map List.sum
  let allocated := !q.otherReducedQuotas.isEmpty || !q.otherSmallQuotas.isEmpty
  [clause True False (.right "Treasury may prevent the small-brewer rate from benefiting production above two million barrels."),
   clause q.lot.foreign False (.reference "US:5051/a/4/A"),
   clause (domestic && allocated) False (.duty "Keep apportionment records and apply each quota to the first eligible removals."),
   clause (domestic && allocated && production.any (· ≤ 2000000) && q.localSmallQuota > 0) False
     (.duty "Notify TTB of the small-rate apportionment."),
   clause (domestic && production.any (· > 2000000)) False (.barred "Small-brewer rate for this year."),
   clause (domestic && taxes.isNone) False (.missing "Group production and apportioned annual quotas within limits."),
   clause amounts.isSome False (.units "gallons at 3.50 dollars per barrel" (amounts.getD (0,0)).1),
   clause amounts.isSome False (.units "gallons at 16 dollars per barrel" (amounts.getD (0,0)).2),
   clause taxes.isSome False (.ratio (taxes.getD 0) 3100)]

def breweryAtLimit : BeerRemovals := ⟨brewDuty,some [2000000],60000,[],6000000,[]⟩
def productionLimit : Rule := rule groupBeerLimit breweryAtLimit

theorem group_members_can_exhaust_small_rate :
    beerAtReducedRate breweryAtLimit = some (31,31) ∧
    beerRemovalCents31 breweryAtLimit = some (31*1950) ∧
    beerRemovalCents31 {breweryAtLimit with combinedProductionBarrels := some [2000000,1]} = some (31*3200) ∧
    beerAtReducedRate {breweryAtLimit with localSmallQuota := 59999, otherSmallQuotas := [1]} = some (0,62) ∧
    beerAtReducedRate {breweryAtLimit with otherSmallQuotas := [1]} = none := by decide +kernel
end TaxLaw.ReviewCorporate
