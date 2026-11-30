import TaxLaw.AfterForeignLosses

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Capacity)

inductive ResourceIncome where
  | extraction | extractionEquipment | refining | carriage | sale | usedAssets | relatedService
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ReceivedHow where
  | direct | interest904 | deemed960 | partnership
  deriving Repr, DecidableEq, ToJson, FromJson
structure OilEntry where
  kind : ResourceIncome
  channel : ReceivedHow
  gross : Nat
  deductions : Nat
  fairMarketPriceCorrection : Int
  taxesAfter901 : Nat
  deriving Repr, ToJson, FromJson
def extracting (e : OilEntry) := e.kind == .extraction || e.kind == .extractionEquipment
def oilProfit (xs : List OilEntry) :=
  (xs.map (fun a => (a.gross:Int)+a.fairMarketPriceCorrection-a.deductions)).sum
def oilTaxes (xs : List OilEntry) := (xs.map (·.taxesAfter901)).sum
structure OilYear where
  lines : List OilEntry
  losses1983Through2008 : Nat
  legacyRecharacterized : Nat
  combinedLossesSince2009 : Nat
  combinedRecharacterized : Nat
  exclusionsFromCurrentLoss : Nat
  company : Bool
  oneCategoryBefore907 : Capacity
  priorOilOldestFirst : List Nat
  oilRoomIn2024 : Nat
  excludesPassiveUSAndPossessionsAfterAllSpecialAdjustments : Bool
  deriving Repr, ToJson, FromJson
def legacyExtraction (x : OilYear) :=
  min (oilProfit (x.lines.filter extracting)).toNat (x.losses1983Through2008-x.legacyRecharacterized)
def newerExtraction (x : OilYear) :=
  min (oilProfit x.lines-legacyExtraction x).toNat (x.combinedLossesSince2009-x.combinedRecharacterized)
def oilIncome907 (x : OilYear) :=
  (oilProfit x.lines - legacyExtraction x - newerExtraction x).toNat

-- Within the same vintage, use §907(f) before §904(c).
-- Earlier vintages of *either* kind absorb general capacity first.
def usedCarry907 (oilRoom creditRoom : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (oil,other) :: slots =>
    let first := min oil (min oilRoom creditRoom)
    let second := min other (creditRoom-first)
    (oil-first,other-second) :: usedCarry907 (oilRoom-first) (creditRoom-first-second) slots
structure OilCredits where
  oilCeiling : Nat
  overallCeiling : Nat
  usedCurrent : Nat
  oldOil : Nat
  oldOrdinary : Nat
  backOil : Nat
  backOrdinary : Nat
  expired : Nat × Nat
  nextOldestFirst : List (Nat × Nat)
  deriving Repr, DecidableEq, ToJson
def useOilCredits (x : OilYear) : Option OilCredits := do
  let q := x.oneCategoryBefore907
  let oil := oilTaxes x.lines
  guard (x.excludesPassiveUSAndPossessionsAfterAllSpecialAdjustments &&
    q.category != .section951A && International.validFor q.ledger q.category && x.priorOilOldestFirst.length == 10 &&
    x.legacyRecharacterized ≤ x.losses1983Through2008 && x.combinedRecharacterized ≤ x.combinedLossesSince2009 &&
    (x.company || q.globalTaxable > 0) && q.otherwiseAvailableNow ≥ oil)
  let cap := International.oilCap q (oilIncome907 x) x.company
  let overall := International.limitation q
  let oilExcess := oil-cap
  let remaining := q.otherwiseAvailableNow-oilExcess
  let excess := remaining-overall
  let current := min remaining overall
  let old := x.priorOilOldestFirst.zip q.ledger.old
  let slots := usedCarry907 (cap-oil) (overall-current) old
  let oilUsed := x.priorOilOldestFirst.sum-(slots.map Prod.fst).sum
  let otherUsed := q.ledger.old.sum-(slots.map Prod.snd).sum
  let backA := min oilExcess (min x.oilRoomIn2024 q.ledger.remainingCapacity2024)
  let backB := min excess (q.ledger.remainingCapacity2024-backA)
  return ⟨cap,overall,current,oilUsed,otherUsed,backA,backB,slots.headD (0,0),
           slots.tail ++ [(oilExcess-backA,excess-backB)]⟩

def pumpingYear (tax : Nat) : OilYear :=
  let q : Capacity := ⟨.general,tax+6000,50000,200000,42000,⟨500::List.replicate 9 0,1600⟩⟩
  ⟨[⟨.extraction,.direct,40000,25000,5000,tax⟩,⟨.carriage,.partnership,45000,20000,0,0⟩],
    20000,10000,10000,5000,0,true,q,3000::List.replicate 9 0,900,true⟩
theorem unused_oil_precedes_same_year_taxes :
    (useOilCredits (pumpingYear 8800)).map (fun r => (r.oilCeiling,r.overallCeiling,r.backOil,r.backOrdinary)) =
      some (6300,10500,900,700) ∧
    ((useOilCredits (pumpingYear 8800)).bind (fun r => r.nextOldestFirst.getLast?)) = some (1600,1100) ∧
    (useOilCredits (pumpingYear 2000)).map (fun r => (r.oldOil,r.oldOrdinary,r.expired)) =
      some (2500,0,(500,500)) := by refine ⟨?_,?_,?_⟩ <;> decide +kernel
theorem oil_carry_cannot_duplicate (oil room : Nat) (old : List (Nat × Nat)) :
    let after := usedCarry907 oil room old
    (after.map Prod.fst).sum ≤ (old.map Prod.fst).sum ∧
    (after.map Prod.snd).sum ≤ (old.map Prod.snd).sum ∧
    (old.map Prod.fst).sum ≤ (after.map Prod.fst).sum + oil ∧
    (old.map Prod.fst).sum + (old.map Prod.snd).sum ≤ (after.map Prod.fst).sum + (after.map Prod.snd).sum + room := by
  induction old generalizing oil room with
  | nil => simp [usedCarry907]
  | cons p tail ih =>
    obtain ⟨a,b⟩ := p
    let o := min a (min oil room)
    let g := min b (room-o)
    have h := ih (oil-o) (room-o-g)
    simp only [o,g,usedCarry907,List.map_cons,List.sum_cons] at h ⊢
    omega
end TaxLaw.CorporateEarningsLaw
