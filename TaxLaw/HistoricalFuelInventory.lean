import TaxLaw.FuelSupplierLicensing
import TaxLaw.DatedCaliforniaFuelRates
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive FuelStoragePlace where
  | ordinaryStorage | approvedTerminalOrRefinery | otherContainerOrEngineTank
  | transit (boughtAndInvoicedEarlier removedBySupplierEarlier enteredBySupplierEarlier : Bool)
  | other
  deriving Repr, ToJson, FromJson
structure InventoryLot where
  product : ExciseLiquid
  milliGallons : Nat
  titled : Bool
  forSale : Bool
  forRemovalOrUse : Bool
  location : FuelStoragePlace
  outsideBulk : Bool
  taxedUnderPriorPart : Bool
  taxPaidStock : Bool
  paidMicroDollars : Nat
  purchasedBeforeSnapshot : Bool
  undyed : Bool
  priorMovement : Option FuelSale.Movement
  deriving Repr, ToJson, FromJson
structure FuelInventory where
  snapshot : Date
  enterprise : FuelEnterprise
  distributorLicenseRequired2001 : Bool
  wholesalerLicenseRequired1995 : Bool
  sellsHereForResaleToRetailerOrForUltimateNonretailerUse : Bool
  wholesalesDieselHere : Bool
  sellsHereForUltimateUse : Bool
  lots : List InventoryLot
  deriving Repr, ToJson, FromJson
def originalStockDate (diesel : Bool) : Date := if diesel then ⟨1995,7,1⟩ else ⟨2002,1,1⟩
def initialStockRole (diesel : Bool) (q : FuelInventory) :=
  if diesel then q.wholesalerLicenseRequired1995 && q.sellsHereForResaleToRetailerOrForUltimateNonretailerUse
  else q.distributorLicenseRequired2001
def originalStorage (diesel : Bool) : FuelStoragePlace → Bool
  | .ordinaryStorage => true | .otherContainerOrEngineTank => diesel | .transit invoiced .. => invoiced
  | _ => false
def newlyTaxedVolume (diesel : Bool) (l : InventoryLot) :=
  let product := if diesel then l.product == .diesel && l.undyed else l.product != .diesel
  let taxable := l.priorMovement.map (fun m => (FuelSale.quantity l.milliGallons m).2)
  if product && l.titled && (l.forSale || l.forRemovalOrUse) && originalStorage diesel l.location &&
       !l.taxedUnderPriorPart then taxable.getD 0 else 0
def initialStockVolume (diesel : Bool) (q : FuelInventory) :=
  if q.snapshot == originalStockDate diesel && initialStockRole diesel q
    then (q.lots.map (newlyTaxedVolume diesel)).sum else 0
def motorInventoryCredit (q : FuelInventory) :=
  if q.snapshot == originalStockDate false && q.distributorLicenseRequired2001 then
    (q.lots.filter (fun l => l.product != .diesel && l.titled && l.taxPaidStock &&
      !l.outsideBulk && l.purchasedBeforeSnapshot)) else []
def initialInventoryRows (src : String) (diesel returns : Bool) (q : FuelInventory) : Plan FuelEffect :=
  let initialDay := originalStockDate diesel
  let correctDay := q.snapshot == initialDay
  let n := initialStockVolume diesel q
  let due := FuelSale.initialStock initialDay.stamp q.snapshot.stamp (initialStockRole diesel q) true true true n
  let credits := motorInventoryCredit q
  let credit := (credits.map (·.paidMicroDollars)).sum
  let files := n > 0 || (!diesel && !credits.isEmpty)
  let imposed := [
    fuelVolumeRow correctDay "Titled untaxed stock for sale, removal or use subject to tax on a prior movement under the new rules." n ++
      [clause correctDay False (.microDollars due)],
    fuelTerm correctDay "Apply these definitions as of the transition date.",
    fuelTerm correctDay (if diesel then "Include eligible storage, containers, vehicle tanks and previously purchased and invoiced shipments in transit."
      else "Include eligible storage facilities and previously purchased and invoiced stock in transit."),
    fuelTerm correctDay "Count only titled stock of the specified fuel.",
    fuelTerm (correctDay && initialStockRole diesel q) (if diesel then
      "California wholesale activity and June 30, 1995 Part 3 license requirement." else "Distributor licensing required under Part 2 at December 31, 2001.")]
  let owned := (q.lots.filter (fun x => x.titled && !x.taxedUnderPriorPart &&
    (if diesel then x.product == .diesel && x.undyed else x.product != .diesel))).map (·.milliGallons)
  let report := fuelVolumeRow files "Report untaxed gallons owned, tax and other required information to the board." owned.sum ++
    [clause files False (.date (if diesel then ⟨1995,9,30⟩ else ⟨2002,2,28⟩)),clause files False (.microDollars due)]
  let balance := if diesel then
      [report,fuelTerm files "Pay tax due to the board with the return."]
    else [report ++ fuelTerm files "Remit net tax payable to the Controller with the return.",
      fuelVolumeRow (!credits.isEmpty) "Report qualifying pre-2002 tax-paid gallons in the bulk system." ((credits.map (·.milliGallons)).sum) ++
      fuelTerm (credit > 0) "Credit against the stock or January supplier return, then succeeding returns until exhausted. Amounts show the credit, net and carry if applied to stock first." ++
      [clause (credit > 0) False (.microDollars credit),clause (credit > 0) False (.microDollars (due-credit)),
       clause (credit > 0) False (.microDollars (credit-due))]]
  ⟨src,if returns then balance else imposed⟩
def raisedStockDate (src : String) : Date := if src == "7361.1" then ⟨2010,7,1⟩ else ⟨2017,11,1⟩
def taxedStorage (l : InventoryLot) :=
  match l.location with
  | .transit invoiced removed entered => invoiced || removed || entered
  | _ => l.outsideBulk
def storageStock (src : String) (l : InventoryLot) :=
  let product := if src == "60050.2" then ExciseLiquid.diesel else .motor
  l.product == product && l.titled && l.forSale && l.taxPaidStock && taxedStorage l
def inventoryWholesaler (src : String) (q : FuelInventory) :=
  q.sellsHereForResaleToRetailerOrForUltimateNonretailerUse && (src != "7361.2" || q.wholesalesDieselHere)
def taxedInventory (src : String) (q : FuelInventory) :=
  let dealer := FuelSale.supplies (enterpriseRoles q.enterprise) || inventoryWholesaler src q || q.sellsHereForUltimateUse
  if q.snapshot == raisedStockDate src && dealer then
    ((q.lots.filter (storageStock src)).map (·.milliGallons)).sum else 0
def stockRate (src : String) : Nat :=
  if src == "7361.1" then 173 else if src == "60050.2" then 200 else
    (standardFuelRate .motor ⟨2017,11,1⟩).getD 0 - (standardFuelRate .motor ⟨2017,10,31⟩).getD 0
def stockChargeMicro (src : String) (q : FuelInventory) :=
  let qty := taxedInventory src q
  if qty ≥ 1000000 then stockRate src * qty else 0
def storageTaxRows (src : String) (q : FuelInventory) : Plan FuelEffect :=
  let day := q.snapshot == raisedStockDate src
  let qty := taxedInventory src q
  ⟨src,[
    fuelVolumeRow day "Storage tax applies to all eligible gallons when their aggregate reaches 1,000 gallons." qty ++
    [clause day False (.millsPerGallon (stockRate src)),clause day False (.microDollars (stockChargeMicro src q)),
     clause (day && qty ≥ 1000000) False (.date (if src == "7361.1" then ⟨2010,8,31⟩ else ⟨2018,1,1⟩))],
    fuelTerm day "Use the statutory inventory and dealer definitions.",
    fuelTerm day "Title to the specified fuel establishes ownership.",
    fuelTerm (day && q.sellsHereForUltimateUse) "Seller to a user qualifies as retailer.",
    fuelTerm day "Include tax-paid stock outside the bulk system and qualifying pre-snapshot purchases, removals or entries in transit.",
    fuelTerm (day && inventoryWholesaler src q) "The seller meets the statutory wholesaler definition." ++
      [clause (day && src == "7361.2" && q.sellsHereForResaleToRetailerOrForUltimateNonretailerUse)
          False (.review "Section 7361.2(b)(4) says diesel sales and motor vehicle fuel use. Verify the application to this wholesaler.")]]⟩
def inventoryExample (diesel transition : Bool) (snapshot : Date) (volume : Nat) : FuelInventory :=
  ⟨snapshot,terminalEnterprise,true,true,diesel,diesel,true,
   [⟨if diesel then .diesel else .motor,volume,true,true,false,.ordinaryStorage,true,!transition,!transition,
      if transition then 0 else 1000000,true,true,some (.terminal true true)⟩]⟩
theorem storage_tax_all_stock_at_threshold :
    let sample := inventoryExample false false ⟨2017,11,1⟩
    stockChargeMicro "7361.2" (sample 1000000) = 120000000 ∧
    stockChargeMicro "7361.2" (sample 999999) = 0 ∧
    stockChargeMicro "7361.2" {(sample 1000000) with
      lots := (sample 1000000).lots.map fun x => {x with taxPaidStock := false}} = 0 ∧
    initialStockVolume true (inventoryExample true true ⟨1995,7,1⟩ 999) = 999 ∧
    initialStockVolume false (inventoryExample true true ⟨1995,7,1⟩ 999) = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
