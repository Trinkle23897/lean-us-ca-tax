import TaxLaw.FoodReceipts
namespace TaxLaw.Dine
open Lean
-- Reg. 1603(c)(2). Measure a container in thousandths of a US
-- fluid ounce and bulk candy in thousandths of an avoirdupois
-- ounce. A carton of 40 separate servings is not one container.
structure Serving where
  needsProcessing : Bool
  ordinarySingleServing : Bool
  obviouslyOffPremisesOnly : Bool
  containerMilliFlOz : Option Nat
  milkshakeOrSimilar : Bool
  bulkCandyMilliOz : Option Nat
  deriving ToJson, FromJson, Repr

def suitable (s : Serving) :=
  !s.needsProcessing && s.ordinarySingleServing && !s.obviouslyOffPremisesOnly &&
    (s.milkshakeOrSimilar || s.containerMilliFlOz.getD 0 ≤ 16000) &&
    s.bulkCandyMilliOz.getD 0 < 16000

theorem tests_for_size (s : Serving) :
    suitable s = true ↔ s.needsProcessing = false ∧ s.ordinarySingleServing ∧
    s.obviouslyOffPremisesOnly = false ∧
    (s.milkshakeOrSimilar ∨ s.containerMilliFlOz.getD 0 ≤ 16000) ∧
    s.bulkCandyMilliOz.getD 0 < 16000 := by simp [suitable, and_assoc]

inductive Charge where
  | considerationForEntry | clubMembership | accompaniedOrVouchedClubGuest
  | studentCard | useOfFacilitiesNoSpectatorCharge | free
  deriving ToJson, FromJson, DecidableEq, Repr

structure Gate where
  charge : Charge
  withinMarkedEntranceWhileCharged : Bool
  exemptParkMonumentMarinaCampgroundOrRV : Bool
  sellerEvidenceOfOutsideConsumption : Bool
  deriving ToJson, FromJson, Repr

def admission (x : Gate) :=
  x.charge == .considerationForEntry && x.withinMarkedEntranceWhileCharged &&
    !x.exemptParkMonumentMarinaCampgroundOrRV && !x.sellerEvidenceOfOutsideConsumption

theorem inside_presumption (x : Gate) (entry : x.charge = .considerationForEntry)
    (here : x.withinMarkedEntranceWhileCharged) (nonpark : x.exemptParkMonumentMarinaCampgroundOrRV = false) :
    admission x = true ↔ x.sellerEvidenceOfOutsideConsumption = false := by
  simp [admission,entry,here,nonpark]

inductive Facility where
  | servedForUseAtRetailerOrContractTablesOrTheirTableware
  | passengerOrSpectatorSeatOnly | none
  deriving ToJson, FromJson, DecidableEq, Repr

def usesTables (x : Facility) := x == .servedForUseAtRetailerOrContractTablesOrTheirTableware

structure Parking where
  primarilyForPatronsEating : Bool
  ordinarilyImmediate : Bool
  obviousOffsiteQuantityWithoutUtensilsAndOffsiteUse : Bool
  salesTicketAndDailyAuditRecords : Bool
  deriving ToJson, FromJson, Repr

def driveIn (x : Parking) (usable : Bool) :=
  x.primarilyForPatronsEating && x.ordinarilyImmediate && usable &&
    !x.obviousOffsiteQuantityWithoutUtensilsAndOffsiteUse

def mustDocumentBulk (x : Parking) (usable : Bool) :=
  x.primarilyForPatronsEating && x.ordinarilyImmediate &&
    (!usable || x.obviousOffsiteQuantityWithoutUtensilsAndOffsiteUse)

theorem drive_in_bulk (x : Parking) (s : Bool) (records : mustDocumentBulk x s) :
    driveIn x s = false := by simp [driveIn,mustDocumentBulk] at *; grind

-- A single advertised price is a combination even if itemized
-- on the receipt. Intended hot sale with incidental cooling
-- is the specific Reg. 1603(e) extension to the temperature test.
inductive Temperature where
  | coldOrFrozen | preparedHeated (atSale ambient : Int) (cooledIncidentally : Bool)
  deriving ToJson, FromJson, Repr

def readyHot : Temperature → Bool
  | .coldOrFrozen => false
  | .preparedHeated x y incidental => (x > y) || incidental

def taxableHeat (kind : Retail.FoodKind) (t : Temperature) :=
  Retail.hot kind true (readyHot t) (kind != .combination)

theorem cooled (s a : Int) (k : Retail.FoodKind) (h : s ≤ a) :
    taxableHeat k (.preparedHeated s a false) = false ∧
    (taxableHeat k (.preparedHeated s a true) = true ↔ k ≠ .bakery ∧ k ≠ .beverage) := by
  cases k <;> simp [taxableHeat,Retail.hot,readyHot] <;> omega

theorem one_price (t : Temperature) (warm : readyHot t) :
    taxableHeat .combination t ∧ taxableHeat .soupOrBroth t ∧
      taxableHeat .beverage t = false ∧ taxableHeat .bakery t = false := by
  simp [taxableHeat,Retail.hot,warm]
end TaxLaw.Dine
