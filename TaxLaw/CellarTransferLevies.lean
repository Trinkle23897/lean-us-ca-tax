import TaxLaw.MarketEntries
import TaxLaw.CellarTax
import TaxLaw.ThreeBeverageLevies
import TaxLaw.BondedSpiritsAndLoss

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for DrinkTaxes.FamilyUse
inductive CellarUse where
  | consumption | bondedTransfer | exported | foreignZone | vesselOrAircraft
  | customsForDiplomat | customs | vinegar | research | laboratory | authorizedGovernment
  | toSpirits | nonbeverage | destruction | damagedForManufacture
  deriving Repr, DecidableEq, ToJson, FromJson

structure CellarDisposition where
  tax : DrinkTaxReturn
  purpose : CellarUse
  removalDay : California.Date
  qualifyingPurposeAndPermits : Bool := false
  family? : Option DrinkTaxes.FamilyUse := none
  cider5042a : Bool := false
  scientificInstitution : Bool := false
  withdrawnInsteadForDomesticUse : Bool := false
  importedToBond : Bool := false
  otherPersonWithdraws : Bool := false
  warehouseEntry : Bool := false
  actuallyInSpiritsProduct : Bool := false
  sameProducer : Bool := false
  corporateControl : Bool := false
  independentAssumption : Bool := false
  divestment : Option California.Date := none
  recoveryDay : California.Date := ⟨2025,1,1⟩
  filed? : Option California.Date := none
  returnedProperly : Bool := false
  supervisedDestruction : Bool := false
  casualtyBeforeTitle : Bool := false
  theft : Bool := false
  beforeBreweryRemovalWithoutWrongdoing : Bool := false
  recoveryAtSpiritsPlant : Bool := false
  previouslyPaid : Bool := false
  taxIndemnified : Bool := false
  removedAgain : Bool := false
  previousTaxCents : Nat := 0
  sameDaySameBreweryReturnedGallons : Nat := 0
  wineLoss : DrinkTaxes.Loss := ⟨false,.other,false,false,false,0,0⟩
  useOfAuthorizedWineSpirits : Bool := false
  usedTransferredOrTaxpaid : Nat := 0
  allowable5008Loss : Nat := 0
  unknowingActualUse : Nat := 0
  authorizedSample : Bool := false
  deriving Repr, ToJson, FromJson
def laterRelease (x : CellarDisposition) :=
  if !x.independentAssumption then none
  else x.divestment.map fun d => if d.stamp > x.removalDay.stamp then d else x.removalDay
def qualifiedBeerTransfer (x : CellarDisposition) :=
  x.sameProducer || x.corporateControl || (laterRelease x).isSome
def nonTaxRemoval (x : CellarDisposition) : Bool :=
  if !x.qualifyingPurposeAndPermits || x.withdrawnInsteadForDomesticUse then false
  else if x.tax.shipment.kind == .beer then
    [.exported,.damagedForManufacture,.research,.laboratory,.toSpirits,.customsForDiplomat,
      .vesselOrAircraft,.destruction].contains x.purpose ||
    (x.purpose == .bondedTransfer && qualifiedBeerTransfer x)
  else
    [.bondedTransfer,.exported,.foreignZone,.vesselOrAircraft,.customsForDiplomat,.customs,.vinegar,
      .research,.laboratory,.authorizedGovernment,.toSpirits].contains x.purpose ||
    (x.purpose == .nonbeverage && x.tax.shipment.alcoholBps ≤ 2100)
def exemptCellarGallons (x : CellarDisposition) :=
  let q := x.tax.shipment.wineGallons
  let wine := DrinkTaxes.isWine (chargedDrink x.tax).kind
  if nonTaxRemoval x || (wine && (x.cider5042a || x.scientificInstitution)) then q
  else (x.family?.map (fun f => DrinkTaxes.familyGallons {f with currentGallons := q})).getD 0
def returnAllowance (x : CellarDisposition) :=
  let loss := x.casualtyBeforeTitle && (!x.theft || x.beforeBreweryRemovalWithoutWrongdoing)
  let beer := x.tax.shipment.kind == .beer
  let allowed := if beer then !x.taxIndemnified &&
    (x.returnedProperly || x.supervisedDestruction || loss || x.recoveryAtSpiritsPlant)
    else x.returnedProperly
  if allowed && inSixMonths x.recoveryDay x.filed? then x.previousTaxCents else 0

structure CellarAccount where
  exemptGallons : Nat
  dayOffsetGallons : Nat
  account : DrinkAccount
  refundCents : Nat
  abatedCents : Nat
  lossReliefCents : Nat
  immediateTax : Bool
  responsible : String
  independentRelease : Option California.Date
  continuingWineTax : Bool
  wineSpiritsAccounted : Nat
  deriving Repr, DecidableEq, ToJson

def cellarBill (x : CellarDisposition) : CellarAccount :=
  let d := x.tax
  let s := d.shipment
  let beer := s.kind == .beer
  let free := exemptCellarGallons x
  let offset := if beer then min (s.wineGallons-free) x.sameDaySameBreweryReturnedGallons else 0
  let gallons := s.wineGallons-free-offset
  let liability := drinkBill {d with
    householdExempt := false, shipment := {s with wineGallons := gallons}}
  let immediate := gallons > 0 && (d.unauthorizedProductionOrSmuggling || d.illegalUntaxedDisposition)
  let recovered := returnAllowance x
  let interbond := nonTaxRemoval x && (x.purpose == .bondedTransfer || x.purpose == .toSpirits)
  let responsible := if immediate then (if beer then "Unlawful producer or importer" else "Immediate joint and several")
    else if interbond then "Transferee" else if x.otherPersonWithdraws then "Withdrawer"
    else if d.foreign && !x.importedToBond then "Importer" else if beer then "Brewer" else "Cellar proprietor"
  let used := if !x.useOfAuthorizedWineSpirits then 0
    else x.usedTransferredOrTaxpaid+x.allowable5008Loss+x.unknowingActualUse
  ⟨free,offset,liability,if x.previouslyPaid then recovered else 0,if x.previouslyPaid then 0 else recovered,
   if beer then 0 else AlcoholLaw.wineLoss x.wineLoss,immediate,responsible,
   if beer && interbond then laterRelease x else none,
   !beer && interbond && x.purpose == .toSpirits && !x.actuallyInSpiritsProduct,used⟩
def receivedCellar (x : CellarDisposition) : Option CellarAccount := do
  let a ← priceDrinks x.tax
  guard (a.category != .distillate && x.removalDay.valid && x.divestment.all California.Date.valid &&
    x.recoveryDay.valid && x.filed?.all California.Date.valid &&
    (x.sameDaySameBreweryReturnedGallons == 0 || x.previousTaxCents == 0))
  return cellarBill x

def oneAdultBeer : CellarDisposition :=
  {tax := {brewDuty with qualifiedProducer := false,unauthorizedProductionOrSmuggling := true},
   purpose := .consumption, removalDay := ⟨2025,8,10⟩,family? := some ⟨24,21,1,true,69,62⟩}
def storedWine : CellarDisposition :=
  {tax := orchardTax,purpose := .toSpirits,removalDay := ⟨2025,8,10⟩,qualifyingPurposeAndPermits := true}
theorem one_barrel_above_household_limit :
    (cellarBill oneAdultBeer).exemptGallons = 31 ∧
    (cellarBill oneAdultBeer).account.initialTaxCents = 1800 ∧
    (cellarBill storedWine).continuingWineTax := by decide +kernel

def productAllowanceRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let wine := !beer
  let exempt (b : Bool) := countIf b v.exemptGallons
  let family (b : Bool) := exempt (b && x.family?.isSome)

  List.flatten
    [[[exempt (wine && x.cider5042a)]],
     List.replicate 6 [family wine],
     [[exempt (wine && x.scientificInstitution)],
      [checkIf wine "5370"],
      [checkIf wine "5372"],
      [checkIf wine "5362"]]]

def taxpayerForWineRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let wine := !beer
  let payee (b : Bool) := traceIf b v.responsible
  let transfer := x.purpose == .bondedTransfer || x.purpose == .toSpirits
  let importer := x.tax.foreign

  [[payee wine],
   [payee (wine && !importer)],
   [payee (wine && transfer)],
   [payee (wine && x.otherPersonWithdraws)],
   [payee (wine && importer)],
   [payee (wine && v.immediateTax)],
   [payee wine]]

def returnedWineRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let wine := !beer
  let returnCredit (b : Bool) := ratioIf b (v.refundCents+v.abatedCents : Nat) 100
  let received := x.returnedProperly

  [[returnCredit (wine && received)],
   [returnCredit (wine && received && x.previouslyPaid)],
   [returnCredit (wine && received && !x.previouslyPaid)],
   [returnCredit (wine && received)],
   [dateIf (wine && received) (Procedure.months x.recoveryDay 6)],
   [traceIf (wine && received) "Bonded treatment resumes"]]

def breweryExemptionRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let useAllowed (p : CellarUse) := traceIf (p == x.purpose && nonTaxRemoval x) "Qualified removal"
  let exempt (b : Bool) := countIf b v.exemptGallons
  let family (b : Bool) := exempt (b && x.family?.isSome)

  List.flatten
    [[[useAllowed .exported],
      [useAllowed .damagedForManufacture],
      [useAllowed .laboratory],
      [useAllowed .research]],
     List.replicate 4 [family beer],
     [[useAllowed .toSpirits]],
     List.replicate 5 [useAllowed .customsForDiplomat],
     [[useAllowed .destruction],
      [useAllowed .vesselOrAircraft]]]

def beerCollectionRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let exempt (b : Bool) := countIf b v.exemptGallons
  let family (b : Bool) := exempt (b && x.family?.isSome)
  let dollars (b : Bool) := ratioIf b v.account.netBeforeInterestCents 100
  let payee (b : Bool) := traceIf b v.responsible
  let importer := x.tax.foreign

  [[payee (beer && !importer)],
   [payee (beer && importer), traceIf (beer && importer && x.warehouseEntry) "First warehouse removal"],
   [dollars (beer && v.immediateTax)],
   [traceIf (beer && x.tax.qualifiedProducer) "Qualified brewery"],
   [family beer],
   [dollars (beer && v.immediateTax && importer)],
   [dollars (beer && x.removedAgain)],
   [traceIf beer "Administrative and penal provisions"]]

def beerRecoveriesRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let returnCredit (b : Bool) := ratioIf b (v.refundCents+v.abatedCents : Nat) 100
  let received := x.returnedProperly

  [[returnCredit (beer && (received || x.supervisedDestruction)),countIf beer v.dayOffsetGallons],
   [returnCredit (beer && x.casualtyBeforeTitle)],
   [returnCredit (beer && x.recoveryAtSpiritsPlant)],
   [dateIf beer (Procedure.months x.recoveryDay 6), valueIf (beer && x.taxIndemnified) 0]]

def cellarRemovalRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let wine := !beer
  let useAllowed (p : CellarUse) := traceIf (p == x.purpose && nonTaxRemoval x) "Qualified removal"
  let exempt (b : Bool) := countIf b v.exemptGallons
  let dollars (b : Bool) := ratioIf b v.account.netBeforeInterestCents 100
  let payee (b : Bool) := traceIf b v.responsible
  let transfer := x.purpose == .bondedTransfer || x.purpose == .toSpirits

  List.flatten
    [[[dollars (wine && x.purpose == .consumption)],
      [useAllowed .bondedTransfer, useAllowed .toSpirits]],
     List.replicate 3 [traceIf (wine && x.purpose == .toSpirits) "Spirits product only"],
     [[traceIf v.continuingWineTax "Liability until spirits use"],
      [payee (wine && transfer)],
      [payee (wine && transfer)],
      [exempt (wine && nonTaxRemoval x)],
      [useAllowed .exported],
      [useAllowed .foreignZone],
      [useAllowed .vesselOrAircraft],
      [useAllowed .customsForDiplomat, useAllowed .customs],
      [useAllowed .vinegar],
      [useAllowed .toSpirits],
      [useAllowed .research],
      [useAllowed .laboratory],
      [useAllowed .authorizedGovernment],
      [useAllowed .nonbeverage],
      [useAllowed .customsForDiplomat],
      [traceIf (wine && x.withdrawnInsteadForDomesticUse) "American goods returned"],
      [traceIf (wine && x.purpose == .customsForDiplomat) "Restrict disposition to entitled users"]]]

def lostInCellarRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let wine := !beer
  let loss := x.wineLoss
  let credit (b : Bool) := ratioIf (b && wine) v.lossReliefCents 100

  [[credit true],
   [credit (loss.type == .theft)],
   [credit (loss.type == .voluntary)],
   [checkIf (loss.paidOrAccrued>0) "Proof of loss"]]

def cellarWineSpiritRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let wine := !beer
  let transfer := x.purpose == .bondedTransfer || x.purpose == .toSpirits

  List.flatten
    [List.replicate 6 [traceIf x.useOfAuthorizedWineSpirits "Authorized wine spirits source and transfer"],
     [[countIf x.useOfAuthorizedWineSpirits x.usedTransferredOrTaxpaid],
      [countIf x.useOfAuthorizedWineSpirits v.wineSpiritsAccounted],
      [valueIf x.authorizedSample 0],
      [checkIf x.useOfAuthorizedWineSpirits "Revenue protected transfer"]]]

def beerTransferRows (x : CellarDisposition) : TradeRows :=
  let v := cellarBill x
  let beer := x.tax.shipment.kind == .beer
  let payee (b : Bool) := traceIf b v.responsible
  let bondedBeer := beer && x.purpose == .bondedTransfer && nonTaxRemoval x

  List.flatten
    [[[payee bondedBeer],
      [payee (bondedBeer && x.sameProducer)]],
     List.replicate 3 [payee (bondedBeer && x.corporateControl)],
     List.replicate 3 [payee (bondedBeer && x.independentAssumption)],
     [[dateIf (bondedBeer && v.independentRelease.isSome) (v.independentRelease.getD x.removalDay)]]]

def cellarRecoveriesCalcRule (k : String) (x : CellarDisposition) : Option (Resolution CellarAccount) := do
  guard (["US:5042","US:5043","US:5044","US:5053","US:5054","US:5056","US:5362","US:5370","US:5373","US:5414"].contains k)
  let r ← receivedCellar x
  return .onlyWhen true r r

theorem cellarRecoveriesCalc_exact (k : String) (x : CellarDisposition) (r : CellarAccount) :
    resolve (cellarRecoveriesCalcRule k) x = some r ↔ permits (cellarRecoveriesCalcRule k) x r :=
  prescribed_effect _ _ _

inductive CellarRecoveriesQuestion where
  | productAllowance (facts : CellarDisposition)
  | taxpayerForWine (facts : CellarDisposition)
  | returnedWine (facts : CellarDisposition)
  | breweryExemption (facts : CellarDisposition)
  | beerCollection (facts : CellarDisposition)
  | beerRecoveries (facts : CellarDisposition)
  | cellarRemoval (facts : CellarDisposition)
  | lostInCellar (facts : CellarDisposition)
  | cellarWineSpirit (facts : CellarDisposition)
  | beerTransfer (facts : CellarDisposition)
  deriving Repr, ToJson, FromJson

def cellarRecoveriesPlan : CellarRecoveriesQuestion → Plan TradeEffect
  | .productAllowance x => ⟨"US:5042",productAllowanceRows x⟩
  | .taxpayerForWine x => ⟨"US:5043",taxpayerForWineRows x⟩
  | .returnedWine x => ⟨"US:5044",returnedWineRows x⟩
  | .breweryExemption x => ⟨"US:5053",breweryExemptionRows x⟩
  | .beerCollection x => ⟨"US:5054",beerCollectionRows x⟩
  | .beerRecoveries x => ⟨"US:5056",beerRecoveriesRows x⟩
  | .cellarRemoval x => ⟨"US:5362",cellarRemovalRows x⟩
  | .lostInCellar x => ⟨"US:5370",lostInCellarRows x⟩
  | .cellarWineSpirit x => ⟨"US:5373",cellarWineSpiritRows x⟩
  | .beerTransfer x => ⟨"US:5414",beerTransferRows x⟩

abbrev cellarRecoveriesRule := readPlan cellarRecoveriesPlan
theorem cellarRecoveries_cases (k : String) (x : CellarRecoveriesQuestion) (v : Judgments TradeEffect) :
    resolve (cellarRecoveriesRule k) x = some v ↔ permits (cellarRecoveriesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
