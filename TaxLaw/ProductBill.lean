import TaxLaw.TradeEquipment

namespace TaxLaw.Products
open Lean California

inductive Line where
  | food (facts : Counter)
  | meal (use : SpecialMeal)
  | medical (facts : Medical)
  | sector (facts : Sector)
  | nonprofit (facts : Seller)
  | nursing (facts : Nursing)
  | clean (personalApproval vehicleGrant : Bool)
  | accessibleCar (modifiedPart : Modification)
  | calFresh (taxableBeforeBenefit eligibleBenefit : Nat)
  deriving Repr, ToJson, FromJson

structure Sale where
  date : Date
  situs : Sales.Location
  saleOrUse : Sales.Kind
  priceCents : Nat
  line : Line
  factsDocumentationOtherRulesResolved : Bool
  deriving Repr, ToJson, FromJson

structure PriceResult where
  provision : String
  extent : Effect
  revokedElection : Bool
  excludedCents : Nat
  reducedRatePPM : Nat
  taxCents : Nat
  deriving Repr, ToJson, DecidableEq

def decideLine (date : Date) (price : Nat) : Line → Except String (Result × Nat × Bool)
  | .food c =>
    if c.seller.taxableUnder1_2_3_7 > c.seller.retailFoodSales || c.seller.foodReceipts > c.seller.grossReceipts
        then .error "Resolve both 80% denominators"
    else .ok (on "6359" (normalFood c).1,price,(normalFood c).2)
  | .meal m => .ok (on (mealProvision m) (specialMeal m),price,false)
  | .medical m => .ok (on (medicalSection m) (medicalRelief m),price,false)
  | .sector s =>
    match s with
    | .bullion _ _ eligible =>
      if eligible > price then .error "Include the entire transaction with its qualifying portion"
      else .ok (sector s,eligible,false)
    | .farmTool _ _ h t | .timber _ _ h t =>
      if t = 0 || h > t then .error "Resolve hours" else .ok (sector s,price,false)
    | _ => .ok (sector s,price,false)
  | .nonprofit g =>
    let consistent := match g with
      | .art _ _ _ _ p | .elderly _ _ p _ => p == price
      | .chronic y .. | .children y .. => y == date.year
      | _ => true
    if consistent then .ok (charity g,price,false) else .error "Inconsistent year or unit price"
  | .nursing n =>
    let valid := match n with | .kit _ _ cost total => total == price && cost ≤ total | _ => true
    if valid then .ok (on "6370.2" (pump date n),price,false)
    else .error "Review kit valuation"
  | .clean a g => .ok (clean date.year a g,price,false)
  | .accessibleCar m =>
    if m.attributableCents > price then .error "Modification value exceeds purchase price"
    else
      let part := modified date price m
      .ok (on "6369.4" (part > 0),part,false)
  | .calFresh taxable benefit =>
      if taxable > price || benefit > price then .error "Taxable purchases or CalFresh exceeds sale total"
      else .ok (on "6373" true,price-remaining taxable benefit,false)

def reliefScope (kind : Sales.Kind) : Effect → Bool
  | .exemptBoth => true
  | .exemptSale | .consumer => kind == .retailSale
  | .exemptUse => kind == .taxableUse
  | _ => false

/-- Price exclusive of sales tax. Single rate, no credits or special
    state levies. Consumer status concerns the operator's later sale. -/
def priceBill (s : Sale) : Except String PriceResult := do
  if !s.factsDocumentationOtherRulesResolved then throw "Resolve other rules, documentary requirements and situs"
  let some r := Sales.locationRate s.date s.situs | throw "Resolve 2025 rate"
  let (d,base,revoked) ← decideLine s.date s.priceCents s.line
  if d.effect == .consumer && s.saleOrUse == .taxableUse then
    throw "Determine the operator's purchase or use separately"
  let ex := if reliefScope s.saleOrUse d.effect then min s.priceCents base else 0
  let discount := match d.effect with | .specifiedRate amount => amount | _ => 0
  return ⟨d.provision,d.effect,revoked,ex,r-discount,ppm (s.priceCents-ex) (r-discount)⟩

def buy (item : Line) (price : Nat) : Sale :=
  ⟨⟨2025,7,15⟩,.verifiedAllIn 90000,.retailSale,price,item,true⟩
def foot (custom : Bool) := buy (.medical (.treatment (.footSupport custom false) .writtenPhysicianOrPodiatrist)) 20000

theorem on_sale :
    (priceBill (foot true)).toOption.map PriceResult.taxCents = some 0 ∧
    (priceBill (foot false)).toOption.map PriceResult.taxCents = some 1800 ∧
    (priceBill (buy (.calFresh 6000 3000) 10000)).toOption.map PriceResult.taxCents = some 270 := by decide +kernel

theorem no_purchase_inference :
    reliefScope .taxableUse .exemptSale = false ∧ reliefScope .taxableUse .consumer = false := by decide

end TaxLaw.Products
