import TaxLaw.StatutoryCheck
import TaxLaw.AssessorTypes

namespace TaxLaw.CheckCalifornia.ElectionResult
open Lean StatutoryCheck

/-- SB 364 §2 (former RTC §88) and Art. II §10(a).
    The Secretary certified the November election on December 11, 2020. -/
def solarChange : Option Nat :=
  if Parcel.active88 true then some 20201216 else none

theorem no_change :
    2 * 8213054 ≤ 8213054 + 8885569 ∧ solarChange = none := by decide +kernel

inductive Provision
  | realEstate
  | improvements (alternative : Bool)
  | personalProperty (alternative : Bool)
  deriving Repr, DecidableEq

def operative : Provision → Bool
  | .realEstate => true
  | .improvements alt | .personalProperty alt => alt == solarChange.any (· ≤ 20250101)

def applies : Provision → Prop
  | .realEstate => True
  | .improvements alt | .personalProperty alt =>
      (alt = true ↔ 2 * 8213054 > 8213054 + 8885569 ∧ 20201216 ≤ 20250101)

theorem both_originals :
    operative (.improvements false) ∧ ¬operative (.improvements true) ∧
    operative (.personalProperty false) ∧ ¬operative (.personalProperty true) := by
  decide +kernel

inductive Plant
  | datePalm (age : Nat)
  | fruitOrNutTree
  | grapevine
  | ornamentalTree
  | otherFruitNutOrOrnamentalVine (perennial : Bool)
  | otherVegetation (perennial : Bool)
  deriving Repr, ToJson, FromJson

structure Vegetation where
  plant : Plant
  growingUnseveredOnLand : Bool
  naturalGrowth : Bool
  lienDatesSinceOrchardOrVineyardPlantingSeason : Option Nat
  independentlyExempt : Bool
  deriving Repr, ToJson, FromJson

def firstTaxableLien : Plant → Nat
  | .datePalm _ | .fruitOrNutTree => 5
  | .grapevine => 4
  | _ => 0

def plantClass (p : Vegetation) : Parcel.Object :=
  let exempt := p.independentlyExempt ||
    p.lienDatesSinceOrchardOrVineyardPlantingSeason.any (· < firstTaxableLien p.plant)
  match p.plant with
  | .otherVegetation _ => .other
  | .datePalm age => .fruitNutOrnamentalTreeOrVine p.naturalGrowth exempt (some age)
  | _ => .fruitNutOrnamentalTreeOrVine p.naturalGrowth exempt none

def perennial : Plant → Bool
  | .otherVegetation b | .otherFruitNutOrOrnamentalVine b => b
  | _ => true

inductive Item
  | landPossessionClaimOwnershipOrRight
  | mineMineralQuarryStandingTimberOrIncident
  | buildingStructureFixtureFence (erectedOnLand affixedToLand : Bool)
  | vegetation (p : Vegetation)
  | landAlteration (substantialOtherMaterialAddedToExcavation
      solelyDrainageOrReinforcementUnderRule122 publicFillAddedToTaxableLand : Bool)
  | other
  deriving Repr, ToJson, FromJson

/-- BOE Rules 121 and 122 distinguish unsevered natural or perennial
    vegetation, including young date palms, from improvements. -/
def improvement : Item → Bool
  | .buildingStructureFixtureFence e a => e || a
  | .vegetation p => p.growingUnseveredOnLand && Parcel.improved (plantClass p)
  | .landAlteration material drain fill => fill || (material && !drain)
  | _ => false

def real (item : Item) : Bool :=
  match item with
  | .landPossessionClaimOwnershipOrRight | .mineMineralQuarryStandingTimberOrIncident
  | .landAlteration .. => true
  | .vegetation p =>
      improvement item || (p.growingUnseveredOnLand && (p.naturalGrowth || perennial p.plant))
  | _ => improvement item

def improvingPlant (p : Vegetation) : Prop :=
  let afterSeason := fun n : Nat =>
    ∀ k, p.lienDatesSinceOrchardOrVineyardPlantingSeason = some k → k > n
  p.growingUnseveredOnLand ∧ ¬p.naturalGrowth ∧ ¬p.independentlyExempt ∧
    match p.plant with
    | .datePalm age => age ≥ 8 ∧ afterSeason 4
    | .fruitOrNutTree => afterSeason 4
    | .grapevine => afterSeason 3
    | .ornamentalTree | .otherFruitNutOrOrnamentalVine _ => True
    | .otherVegetation _ => False

def listedImprovement : Item → Prop
  | .buildingStructureFixtureFence e a => e ∨ a
  | .vegetation p => improvingPlant p
  | .landAlteration material drain fill => (material ∧ ¬drain) ∨ fill
  | _ => False

def land : Item → Prop
  | .landPossessionClaimOwnershipOrRight | .mineMineralQuarryStandingTimberOrIncident => True
  | .vegetation p =>
    p.growingUnseveredOnLand ∧ (p.naturalGrowth ∨ perennial p.plant) ∧ ¬improvingPlant p
  | .landAlteration material drain fill => ¬fill ∧ (drain ∨ ¬material)
  | _ => False

theorem improvement_agrees (x : Item) : improvement x = true ↔ listedImprovement x := by
  cases x with
  | vegetation p =>
    cases a : p.plant <;> cases b : p.lienDatesSinceOrchardOrVineyardPlantingSeason <;>
      simp [improvement,listedImprovement,improvingPlant,plantClass,Parcel.improved,firstTaxableLien,a,b] <;> grind
  | _ => simp [improvement, listedImprovement] <;> grind

theorem real_agrees (x : Item) : real x = true ↔ land x ∨ listedImprovement x := by
  cases x <;> simp [real,improvement_agrees,land,listedImprovement] <;> grind

structure Asset where
  capableOfPrivateOwnership : Bool
  item : Item
  deriving Repr, ToJson, FromJson

def classify (k : Provision) (x : Asset) : Outcome Bool :=
  if !operative k then .outside
  else
    let belongs := match k with
      | .realEstate => real x.item
      | .improvements _ => improvement x.item
      | .personalProperty _ => !real x.item
    .ordinary (x.capableOfPrivateOwnership && belongs)

def definition (k : Provision) (x : Asset) (y : Outcome Bool) : Prop :=
  let included := match k with
    | .realEstate => land x.item ∨ listedImprovement x.item
    | .improvements _ => listedImprovement x.item
    | .personalProperty _ => ¬land x.item ∧ ¬listedImprovement x.item
  (¬applies k ∧ y = .outside) ∨
    (applies k ∧ ∃ b, (b = true ↔ x.capableOfPrivateOwnership ∧ included) ∧ y = .ordinary b)

theorem classification_agrees (k : Provision) (x : Asset) (y : Outcome Bool) :
    classify k x = y ↔ definition k x y := by
  have hi := improvement_agrees x.item
  have hr := real_agrees x.item
  cases k <;> cases h : x.capableOfPrivateOwnership <;>
    simp [classify,definition,operative,applies,no_change.2,h] <;> grind

def palm (age : Nat) : Asset :=
  ⟨true,.vegetation ⟨.datePalm age,true,false,some age,false⟩⟩

def property (k : Provision) : Rule := rule (definition k) (classify k) (classification_agrees k) (palm 7)

theorem exclusive_texts (x : Asset) :
    classify (.improvements true) x = .outside ∧
    classify (.improvements false) x ≠ .outside ∧
    classify (.personalProperty true) x = .outside ∧
    classify (.personalProperty false) x ≠ .outside := by
  simp [classify,operative,no_change.2]

theorem partition (x : Asset) (h : x.capableOfPrivateOwnership) :
    (classify (.personalProperty false) x = .ordinary true ↔
      classify .realEstate x = .ordinary false) := by
  simp [classify,operative,no_change.2,h]

theorem rooted_palm (age : Nat) :
    let plant := (palm age).item
    let c := Parcel.Object.fruitNutOrnamentalTreeOrVine false false (some age)
    Parcel.real ⟨true,c,false⟩ = real plant ∧ Parcel.improved c = improvement plant := by
  simp [Parcel.real, real, palm, perennial, improvement, plantClass, firstTaxableLien, Parcel.improved]
  grind

theorem palms_and_nursery_stock :
    classify .realEstate (palm 7) = .ordinary true ∧
    classify (.personalProperty false) (palm 7) = .ordinary false ∧
    classify (.improvements false) (palm 7) = .ordinary false ∧
    classify (.improvements false) (palm 8) = .ordinary true ∧
    classify (.personalProperty false) ⟨true,.vegetation ⟨.fruitOrNutTree,false,false,none,false⟩⟩ =
      .ordinary true := by decide +kernel

end TaxLaw.CheckCalifornia.ElectionResult
