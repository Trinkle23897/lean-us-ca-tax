import TaxLaw.MarketEntries
import TaxLaw.AlcoholAccounts
import TaxLaw.BeverageSales
import TaxLaw.ProductLossRelief
import TaxLaw.ExciseDisclosures
import TaxLaw.ReturnExcess
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
namespace BeverageReporting
deriving instance Repr, ToJson, FromJson for DrinkTaxes.Report, DrinkTaxes.ReturnedBeer
end BeverageReporting

structure BeverageDisposition where
  dryOunces : Nat := 0
  dryAlcoholByWeightBP : Nat := 0
  alreadyPaidCents : Nat := 0
  beerFloor1959Gallons : Nat := 0
  authorizedMilitaryExchange : Bool := false
  authorizedServiceClub : Bool := false
  brandy23108 : Bool := false
  taxPaidBeerOrWineThenExported : Bool := false
  taxPaidBeerOrWineDestroyedUnderSupervision : Bool := false
  purchasedWineTaxPaidFromOtherGrower : Bool := false
  eligibleBeerPurchaser : Bool := false
  stateLossMalicious : Bool := false
  additionalReportRequested : Bool := false
  filedAdditionalElectronicAuthenticated : Bool := false
  sale : Option DrinkTaxes.SalesAccount := none
  inventory : Option DrinkTaxes.Report := none
  returned : Option DrinkTaxes.ReturnedBeer := none
  federalLoss : Option DrinkTaxes.DamageClaim := none
  stateLoss : Option ExciseReimbursement.LostStock := none
  field : Option StateTrade.Field := none
  deriving Repr, FromJson, ToJson

structure BeverageAmounts where
  shipment : Option DrinkTaxes.DoubleTax
  dryBaseCents : Nat
  beerPresumption : Bool
  spiritsPresumption : Bool
  rebutted : Bool
  military : Bool
  credits : Option (Nat × Nat)
  priorCredit : Option Nat
  federalLoss : Option DrinkTaxes.ReliefClaim
  stateLoss : Option ExciseReimbursement.LostRefund
  disclosure : Option StateTrade.Access
  deriving Repr, DecidableEq, ToJson

def dutiesOnAlcohol (x : BeverageDisposition) : BeverageAmounts :=
  let beer := x.sale.any (fun s => s.state == .beer)
  let spirits := x.sale.any (fun s => s.state == .distilled)
  let rebut := x.inventory.any DrinkTaxes.rebutDistilled
  let beerRebut := x.inventory.any (fun q => q.triggeringAcquisitionOrRemoval && !DrinkTaxes.presumedSale q true)
  let military := spirits && (x.authorizedMilitaryExchange || x.authorizedServiceClub)
  let exception := military || (spirits && (x.brandy23108 || rebut)) || (beer && beerRebut)
  let entitled := !spirits && x.sale.isSome &&
      (x.taxPaidBeerOrWineThenExported || x.taxPaidBeerOrWineDestroyedUnderSupervision)
  let credits := x.returned.map DrinkTaxes.beerRecovery
  let prior := if credits.isSome then credits.map (fun t => t.1+t.2)
      else some (if entitled || military then x.alreadyPaidCents else 0)
  { shipment := x.sale.bind (fun t => (DrinkTaxes.combined {t with stateExemption := t.stateExemption || exception}).toOption)
    dryBaseCents := DrinkTaxes.drySpirits x.dryOunces x.dryAlcoholByWeightBP
    beerPresumption := beer && x.inventory.any (fun t => DrinkTaxes.presumedSale t true)
    spiritsPresumption := spirits && x.inventory.any (·.triggeringAcquisitionOrRemoval) && !rebut
    rebutted := rebut
    military := military
    credits := credits
    priorCredit := prior
    federalLoss := x.federalLoss.bind fun t => (DrinkTaxes.lossSupport t).toOption
    stateLoss := x.stateLoss.map ExciseReimbursement.disaster
    disclosure := x.field.map StateTrade.access }

def applyDutiesOnAlcohol (x : BeverageDisposition) := some (dutiesOnAlcohol x)
def liquidShipment (strength : Nat) (exchange : Bool) : BeverageDisposition :=
  {sale := some (DrinkTaxes.distilled strength false),authorizedMilitaryExchange := exchange,
   stateLoss := some (ExciseReimbursement.oneLoss 25000 false),federalLoss := some (DrinkTaxes.floods false false 25000)}

theorem proof_strength_and_exception :
   (dutiesOnAlcohol (liquidShipment 5000 false)).shipment.map (·.stateSurtaxCents) = some 130000 ∧
   (dutiesOnAlcohol (liquidShipment 5100 false)).shipment.map (·.stateSurtaxCents) = some 260000 ∧
   (dutiesOnAlcohol (liquidShipment 5100 true)).shipment.map (·.stateBaseCents) = some 0 := by decide +kernel

def beerWine32010Rows (x : BeverageDisposition) : TradeRows :=


  [[traceIf x.sale.isSome "Supersede local alcohol excises"],
   [traceIf x.sale.isSome "Preserve sales, use and transaction taxes"]]

def beerWine32151Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let spirits := x.sale.any (fun y => y.state == .distilled)
  let atRate (k : DrinkTaxes.StateKind) (low high : Nat) (extra : Bool) := centProjection (v.shipment.filter fun _ => x.sale.any (fun t => t.state == k && t.us.alcoholBps ≥ low && t.us.alcoholBps ≤ high)) (fun s => if extra then s.stateSurtaxCents else s.stateBaseCents)

  [[centProjection (v.shipment.filter fun _ => !spirits) (·.stateBaseCents)],
   [atRate .beer 0 10000 false],
   [atRate .still 0 1400 false],
   [atRate .still 1401 10000 false],
   [atRate .sparklingOtherThanHardCider 0 10000 false],
   [atRate .sparklingHardCider 0 10000 false],
   [pay (x.beerFloor1959Gallons > 0) (2*x.beerFloor1959Gallons)],
   [dateIf (x.beerFloor1959Gallons > 0) ⟨1959,7,31⟩]]

def beerWine32171Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let ok (b : Bool) := traceIf b "Applicable"
  let rebut (p : DrinkTaxes.Report → Bool) := ok (x.inventory.any (fun s => s.provedAsRequired && p s))

  [[ok v.beerPresumption],
   [rebut (·.eligibleManufacturerInBond)],
   [rebut (fun t => DrinkTaxes.outOfState t false)],
   [rebut (·.separateExemption)]]

def beerWine32176Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let beer := x.sale.any (fun y => y.state == .beer)
  let spirits := x.sale.any (fun y => y.state == .distilled)
  let wine := x.sale.isSome && !beer && !spirits
  let claim (eligible : Bool) := centProjection (v.priorCredit.filter fun _ => eligible) id

  [[claim ((beer || wine) && (x.taxPaidBeerOrWineThenExported || x.taxPaidBeerOrWineDestroyedUnderSupervision))],
   [centProjection v.credits (fun z => z.1)],
   [claim (wine && x.purchasedWineTaxPaidFromOtherGrower && x.taxPaidBeerOrWineThenExported)],
   [claim (beer && x.eligibleBeerPurchaser && x.taxPaidBeerOrWineThenExported)]]

def beerWine32201Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let atRate (k : DrinkTaxes.StateKind) (low high : Nat) (extra : Bool) := centProjection (v.shipment.filter fun _ => x.sale.any (fun t => t.state == k && t.us.alcoholBps ≥ low && t.us.alcoholBps ≤ high)) (fun s => if extra then s.stateSurtaxCents else s.stateBaseCents)

  [[atRate .distilled 0 10000 false],
   [atRate .distilled 0 5000 false,pay (x.dryAlcoholByWeightBP ≤ 5000) v.dryBaseCents],
   [atRate .distilled 5001 10000 false,pay (x.dryAlcoholByWeightBP > 5000) v.dryBaseCents]]

def beerWine32211Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let ok (b : Bool) := traceIf b "Applicable"
  let rebut (p : DrinkTaxes.Report → Bool) := ok (x.inventory.any (fun s => s.provedAsRequired && p s))

  [[ok v.spiritsPresumption],
   [rebut (·.stillInPossession)],
   [rebut (·.transferredEligibleLicensee)],
   [rebut (fun t => DrinkTaxes.outOfState t true)],
   [rebut (·.accidentalLoss)],
   [rebut (·.unaccountedWithinTolerance)],
   [rebut (·.separateExemption)]]

def beerWine32212Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let ok (b : Bool) := traceIf b "Applicable"
  let spirits := x.sale.any (fun y => y.state == .distilled)

  [[ok (spirits && v.rebutted)],
   [ok (spirits && x.brandy23108)],
   [ok (x.inventory.any (fun z => z.provedAsRequired))]]

def beerWine32220Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let atRate (k : DrinkTaxes.StateKind) (low high : Nat) (extra : Bool) := centProjection (v.shipment.filter fun _ => x.sale.any (fun t => t.state == k && t.us.alcoholBps ≥ low && t.us.alcoholBps ≤ high)) (fun s => if extra then s.stateSurtaxCents else s.stateBaseCents)

  [[centProjection v.shipment (fun z => z.stateSurtaxCents)],
   [atRate .beer 0 10000 true],
   [atRate .still 0 1400 true],
   [atRate .still 1401 10000 true],
   [atRate .sparklingHardCider 0 10000 true],
   [atRate .distilled 0 5000 true],
   [atRate .distilled 5001 10000 true]]

def beerWine32407Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[centProjection v.stateLoss (fun z => z.amount)],
   [ok (x.stateLoss.any (fun z => z.qualifyingStateLoss && !x.stateLossMalicious))],
   [ok (x.stateLoss.any (fun z => z.qualifyingStateLoss && x.stateLossMalicious && !z.theft))],
   [ok (x.stateLoss.any (fun z => z.satisfactoryProofOfUnsaleableLoss && !z.otherwiseReimbursed))],
   [day (x.stateLoss.map (fun z => Procedure.months z.lost 6))],
   [ok (x.stateLoss.any (fun z => z.taxInPrice ≥ 25000))]]

def beerWine32452Rows (x : BeverageDisposition) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok x.additionalReportRequested],
   [ok x.filedAdditionalElectronicAuthenticated],
   [checkIf (x.additionalReportRequested && !x.filedAdditionalElectronicAuthenticated) "Determine failure or refusal to report"]]

def beerWine32457_1Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let ok (b : Bool) := traceIf b "Applicable"
  let disclose (f : StateTrade.Form) (a : StateTrade.Access) := ok (x.field.any (fun t => t.form == f) && v.disclosure == some a)

  [[disclose .wineGrower .mandatory],
   [disclose .wineGrower .prohibited],
   [ok (x.field.any (fun z => z.form == .wineGrower && z.naturalPersonTaxpayerNameOrAddress))],
   [ok (x.field.any (fun z => z.form == .wineGrower && z.optOutApplies))],
   [ok (x.field.any (fun z => z.form == .wineGrower && z.optOutApplies))],
   [traceIf (x.field.any (fun t => t.form == .wineGrower)) "Amend return with election information"]]

def beerWine32457_2Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let ok (b : Bool) := traceIf b "Applicable"
  let disclose (f : StateTrade.Form) (a : StateTrade.Access) := ok (x.field.any (fun t => t.form == f) && v.disclosure == some a)

  [[disclose .beerManufacturer .mandatory],
   [disclose .beerManufacturer .prohibited],
   [ok (x.field.any (fun z => z.form == .beerManufacturer && z.naturalPersonTaxpayerNameOrAddress))],
   [ok (x.field.any (fun z => z.form == .beerManufacturer && z.optOutApplies))],
   [ok (x.field.any (fun z => z.form == .beerManufacturer && z.optOutApplies))],
   [traceIf (x.field.any (fun t => t.form == .beerManufacturer)) "Amend return with election information"]]

def beerWine32177_5Rows (x : BeverageDisposition) : TradeRows :=
  let v := dutiesOnAlcohol x
  let ok (b : Bool) := traceIf b "Applicable"
  let spirits := x.sale.any (fun y => y.state == .distilled)
  let claim (eligible : Bool) := centProjection (v.priorCredit.filter fun _ => eligible) id

  [[ok v.military],
   [ok (spirits && x.authorizedMilitaryExchange)],
   [ok (spirits && x.authorizedServiceClub)],
   [claim v.military]]

def beverageExcisesCalcRule (k : String) (x : BeverageDisposition) : Option (Resolution BeverageAmounts) := do
  guard (["CA:32010@RTC32010.1982454172","CA:32151@RTC32151.19591125","CA:32171@RTC32171.1957322","CA:32176@RTC32176.199555545","CA:32201@RTC32201.1978827","CA:32211@RTC32211.19551842","CA:32212@RTC32212.19551842","CA:32220@RTC32220.19918811","CA:32407@RTC32407.1979633","CA:32452@RTC32452.202449954","CA:32457.1@RTC32457.1.20227023","CA:32457.2@RTC32457.2.20232141","CA:32177.5@RTC32177.5.201811847"].contains k)
  let r ← applyDutiesOnAlcohol x
  return .onlyWhen true r r

theorem beverageExcisesCalc_exact (k : String) (x : BeverageDisposition) (r : BeverageAmounts) :
    resolve (beverageExcisesCalcRule k) x = some r ↔ permits (beverageExcisesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive BeverageExcisesQuestion where
  | beerWine32010 (facts : BeverageDisposition)
  | beerWine32151 (facts : BeverageDisposition)
  | beerWine32171 (facts : BeverageDisposition)
  | beerWine32176 (facts : BeverageDisposition)
  | beerWine32201 (facts : BeverageDisposition)
  | beerWine32211 (facts : BeverageDisposition)
  | beerWine32212 (facts : BeverageDisposition)
  | beerWine32220 (facts : BeverageDisposition)
  | beerWine32407 (facts : BeverageDisposition)
  | beerWine32452 (facts : BeverageDisposition)
  | beerWine32457_1 (facts : BeverageDisposition)
  | beerWine32457_2 (facts : BeverageDisposition)
  | beerWine32177_5 (facts : BeverageDisposition)
  deriving Repr, ToJson, FromJson

def beverageExcisesPlan : BeverageExcisesQuestion → Plan TradeEffect
  | .beerWine32010 x => ⟨"CA:32010@RTC32010.1982454172",beerWine32010Rows x⟩
  | .beerWine32151 x => ⟨"CA:32151@RTC32151.19591125",beerWine32151Rows x⟩
  | .beerWine32171 x => ⟨"CA:32171@RTC32171.1957322",beerWine32171Rows x⟩
  | .beerWine32176 x => ⟨"CA:32176@RTC32176.199555545",beerWine32176Rows x⟩
  | .beerWine32201 x => ⟨"CA:32201@RTC32201.1978827",beerWine32201Rows x⟩
  | .beerWine32211 x => ⟨"CA:32211@RTC32211.19551842",beerWine32211Rows x⟩
  | .beerWine32212 x => ⟨"CA:32212@RTC32212.19551842",beerWine32212Rows x⟩
  | .beerWine32220 x => ⟨"CA:32220@RTC32220.19918811",beerWine32220Rows x⟩
  | .beerWine32407 x => ⟨"CA:32407@RTC32407.1979633",beerWine32407Rows x⟩
  | .beerWine32452 x => ⟨"CA:32452@RTC32452.202449954",beerWine32452Rows x⟩
  | .beerWine32457_1 x => ⟨"CA:32457.1@RTC32457.1.20227023",beerWine32457_1Rows x⟩
  | .beerWine32457_2 x => ⟨"CA:32457.2@RTC32457.2.20232141",beerWine32457_2Rows x⟩
  | .beerWine32177_5 x => ⟨"CA:32177.5@RTC32177.5.201811847",beerWine32177_5Rows x⟩

abbrev beverageExcisesRule := readPlan beverageExcisesPlan
theorem beverageExcises_cases (k : String) (x : BeverageExcisesQuestion) (v : Judgments TradeEffect) :
    resolve (beverageExcisesRule k) x = some v ↔ permits (beverageExcisesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
