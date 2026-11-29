import TaxLaw.FoodClaim
namespace TaxLaw.Dine
open Lean
open California SourceReading

-- RTC §6364. Classify the kind by customary buyer return for
-- reuse, not by whether one particular basket was sent back.
-- No special rental/deposit computation here.
inductive Packaging where
  | soldEmpty (buyerPacksAndSellsTogether resoldForRefilling
      buyerPacksHumanFoodToShip foodWillBeSold : Bool)
  | leasedEmpty (buyerPacksHumanFoodToShip foodWillBeSold : Bool)
  | soldFilled (contentsTaxable retail : Bool)
  deriving FromJson, ToJson, Repr

def containerCovered (returnable : Bool) : Packaging → Bool
  | .soldEmpty pair refill food sale =>
    (!returnable && pair) || (returnable && refill) || (food && sale)
  | .leasedEmpty food sale => food && sale
  | .soldFilled taxable retail => !taxable || (returnable && retail)

theorem sold_with_goods (r taxable retail : Bool) :
    containerCovered r (.soldFilled taxable retail) = true ↔
      taxable = false ∨ (r ∧ retail) := by simp [containerCovered]

theorem sold_for_packing (r pair refill food sale : Bool) :
    containerCovered r (.soldEmpty pair refill food sale) = true ↔
      (r = false ∧ pair) ∨ (r ∧ refill) ∨ (food ∧ sale) := by
  simp [containerCovered,or_assoc]

theorem leased_for_food (r food sale : Bool) :
    containerCovered r (.leasedEmpty food sale) = true ↔ food ∧ sale := by
  simp [containerCovered]

def containers : Article "CA:6364" := ⟨direct (fun _ : Bool × Packaging => true)
  (fun x => containerCovered x.1 x.2)⟩

-- Reg. 1602(b),(c). Additive, tax-exclusive retail values.
-- Food is otherwise exempt and the nonfood parts otherwise taxable.
inductive Gift where
  | mixed (food nonfood container : Nat) (recordsOfCosts : Option Bool)
  | bakery (edible decorations : Nat) (separatePrice : Bool)
  deriving ToJson, FromJson, Repr

def Gift.price : Gift → Nat
  | .mixed a b c _ => a+b+c
  | .bakery a b _ => a+b

inductive Portion where
  | exempt | taxOn (base : Nat) | fullPricePermitted | review
  deriving ToJson, Repr, DecidableEq

def Gift.portion : Gift → Portion
  | .mixed f n c proof =>
    if 10*n ≤ f+n then
      if 2*c ≤ f+n+c then .exempt else .review
    else match proof with
      | some true => .taxOn n
      | some false => .fullPricePermitted
      | none => .review
  | .bakery f n separatePrice =>
    if separatePrice || 2*n > f+n then .taxOn n else .exempt

theorem gift_small_items (f n c : Nat) (proof : Option Bool) :
    (Gift.mixed f n c proof).portion = .exempt ↔ 10*n ≤ f+n ∧ 2*c ≤ f+n+c := by
  unfold Gift.portion; cases proof <;> grind

theorem gift_records (f n c : Nat) (h : 10*n > f+n) :
    (Gift.mixed f n c (some true)).portion = .taxOn n ∧
    (Gift.mixed f n c (some false)).portion = .fullPricePermitted ∧
    (Gift.mixed f n c none).portion = .review := by
  simp [Gift.portion, Nat.not_le.mpr h]

theorem cake (f deco : Nat) (separatePrice : Bool) :
    (Gift.bakery f deco separatePrice).portion = .taxOn deco ↔ separatePrice ∨ deco > f := by
  simp [Gift.portion]; grind

structure Box where
  date : Date
  location : Sales.Location
  item : Gift
  deriving FromJson, ToJson, Repr

structure BoxTotal where
  decision : Portion
  grossPrice : Nat
  requiredTaxCents : Option Nat
  taxIfFullPriceUsedCents : Option Nat
  deriving Repr, ToJson, DecidableEq

def pack (x : Box) : Except String BoxTotal := do
  let some r := Sales.locationRate x.date x.location | throw "Verify date, district and tax rate."
  if let .mixed a b .. := x.item then
    if a == 0 || b == 0 then throw "Both food and nonfood must have positive retail value."
  if x.item.price = 0 then throw "Expected a positive tax-exclusive retail price."
  let entire := x.item.price
  match x.item.portion with
  | .review => return ⟨.review,entire,none,none⟩
  | .fullPricePermitted => return ⟨.fullPricePermitted,entire,none,some (Sales.gross entire 0 r)⟩
  | .exempt => return ⟨.exempt,entire,some 0,none⟩
  | .taxOn n => return ⟨.taxOn n,entire,some (Sales.gross n 0 r),none⟩

def exampleGift (v : Gift) : Box := ⟨⟨2025,4,15⟩,.verifiedAllIn 82500,v⟩
def platter (proof : Option Bool) := exampleGift (.mixed 2200 500 300 proof)

theorem publication_106 :
    (pack (platter (some true))).toOption = some ⟨.taxOn 500,3000,some 41,none⟩ ∧
    (pack (platter (some false))).toOption = some ⟨.fullPricePermitted,3000,none,some 248⟩ ∧
    (pack (exampleGift (.mixed 4500 500 1000 none))).toOption = some ⟨.exempt,6000,some 0,none⟩ := by
  decide +kernel
end TaxLaw.Dine
