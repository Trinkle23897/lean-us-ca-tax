import TaxLaw.FoodProducts

namespace TaxLaw.Products
open Lean SourceReading California

inductive MachineProduct where
  | coldFood | coldFoodDrink | separateHotCoffeeTeaOrChocolate | otherHotFood
  | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure Batch where
  date : Date
  location : Sales.Location
  item : MachineProduct
  coinUnsortedRandomEqualNoChoice : Bool
  nonprofitCharityOrEducation : Bool
  libraryOrContractCopiesByCoinAtLibrary : Bool
  qualifiesSchoolMeal : Bool
  qualifies6370 : Bool
  unitCents : Nat
  units : Nat
  deriving Repr, ToJson, FromJson

def isConsumer (x : Batch) :=
  (x.item != .other && x.unitCents ≤ 15) ||
  (x.item == .coldFood && x.coinUnsortedRandomEqualNoChoice && x.unitCents ≤ 25)
def libraryOrCharity (x : Batch) :=
  (x.nonprofitCharityOrEducation && x.unitCents ≤ 15) || x.libraryOrContractCopiesByCoinAtLibrary
def fractionTaxable (year : Nat) := if year == 1988 then 77 else if year == 1989 then 55 else 33

inductive Vendor where | consumer | exempt | retailer (pc : Nat)
  deriving Repr, DecidableEq, ToJson

def vendingRule (x : Batch) : Vendor :=
  if isConsumer x || libraryOrCharity x || x.qualifies6370 then .consumer
  else if x.qualifiesSchoolMeal && x.item != .other then .exempt
  else match x.item with
  | .otherHotFood | .other => .retailer 100
  | _ => .retailer (fractionTaxable x.date.year)

structure VendingReceipt where
  vendor : Vendor
  grossCollectedCents : Nat
  taxableCents : Nat
  taxIncludedCents : Nat
  remainderCents : Nat
  deriving Repr, ToJson, DecidableEq

/-- CDTFA Reg. 1574. Divide tax-inclusive receipts by 1 + share * rate.
    Consumer status does not settle purchase/use tax of the operator. -/
def coinAmount (price ratePPM : Nat) (status : Vendor) : VendingReceipt :=
  let pc := match status with | .retailer b => min b 100 | _ => 0
  let denominator := 100000000 + pc*ratePPM
  let taxable := min price ((price*pc*1000000+denominator/2)/denominator)
  let tax := min (price-taxable) (if pc == 100 then price-taxable else ppm taxable ratePPM)
  ⟨status,price,taxable,tax,price-taxable-tax⟩

def vending (s : Batch) : Except String VendingReceipt := do
  let some rate := Sales.locationRate s.date s.location | throw "Resolve 2025 district and rate"
  if s.unitCents = 0 || s.units = 0 || (s.libraryOrContractCopiesByCoinAtLibrary && s.item != .other) then
    throw "Provide a nonempty, homogeneous batch of sales"
  return coinAmount (s.unitCents*s.units) rate (vendingRule s)

def fromMachine : Article "CA:6359.2" :=
  ⟨direct (fun s => s.date.year ≥ 1988) vendingRule⟩
def coinBulk : Article "CA:6359.4" := ⟨direct (fun _ => true) isConsumer⟩
def copyMachine : Article "CA:6359.45" := ⟨direct (fun _ => true) libraryOrCharity⟩

def candies (price : Nat) : Batch :=
  ⟨⟨2025,7,2⟩,.verifiedAllIn 72500,.coldFood,true,false,false,false,false,price,10000⟩

theorem cdtfa_example :
    (vending (candies 100)).toOption =
      some ⟨.retailer 33,1000000,322289,23366,654345⟩ := by decide +kernel

theorem no_missing_cents (c m : Nat) (status : Vendor) :
    let receipt := coinAmount c m status
    receipt.taxableCents+receipt.taxIncludedCents+receipt.remainderCents = c := by
  dsimp [coinAmount]; omega

theorem separate_operator :
    vendingRule (candies 25) = .consumer ∧ vendingRule (candies 26) = .retailer 33 ∧
    vendingRule {candies 25 with item := .separateHotCoffeeTeaOrChocolate} = .retailer 33 ∧
    vendingRule {candies 25 with item := .otherHotFood} = .retailer 100 := by decide +kernel

end TaxLaw.Products
