import TaxLaw.FoodProducts
import TaxLaw.ListedRule
namespace TaxLaw.Dine
open Lean
-- RTC 6359(b)-(c), Reg. 1602(a). "Includes" is open-ended.
-- Classification determines food status only. Other exemptions
-- (e.g. §6369) are separate even for a nonfood product.
inductive Pantry where
  | cereal | margarine | meat | fish | eggs | vegetables | fruit
  | spicesSalt | sugar | candyGumConfectionery | coffeeAndSubstitutes | tea | cocoa
  deriving ToJson, FromJson, DecidableEq, Repr

inductive Bottle where
  | ordinary | spirituous | maltLiquor | wine | carbonated | effervescentWater
  deriving ToJson, FromJson, DecidableEq, Repr

structure Formula where
  food : Bool
  representedForSpecialDietSolelyForInfants : Bool
  simulatesHumanMilk : Bool
  partialOrCompleteMilkSubstitute : Bool
  deriving ToJson, FromJson, Repr

def infant (x : Formula) :=
  x.food && x.representedForSpecialDietSolelyForInfants &&
    (x.simulatesHumanMilk || x.partialOrCompleteMilkSubstitute)

theorem formula_321z (x : Formula) :
    infant x = true ↔ x.food ∧ x.representedForSpecialDietSolelyForInfants ∧
      (x.simulatesHumanMilk ∨ x.partialOrCompleteMilkSubstitute) := by simp [infant,and_assoc]

inductive Basis where
  | priorInterpretation | declaratoryAmendment
  deriving ToJson, FromJson, DecidableEq, Repr

def basisFor (stamp : Nat) : Basis :=
  if stamp < 20260927 then .priorInterpretation else .declaratoryAmendment

theorem basis_in_2025 (t : California.Date) (h : t.valid2025) :
    basisFor t.stamp = .priorInterpretation := by
  simp [California.Date.valid2025,California.Date.valid] at h
  simp [basisFor,California.Date.stamp]; grind

structure Daily where
  highQualityProteinMilligrams : Nat
  calories : Nat
  a : Bool
  b1 : Bool
  c : Bool
  d : Bool
  riboflavin : Bool
  niacinOrNiacinamide : Bool
  calcium : Bool
  phosphorus : Bool
  iron : Bool
  iodine : Bool
  deriving ToJson, FromJson, Repr

def vitamins (x : Daily) :=
  x.a && x.b1 && x.c && x.d && x.riboflavin && x.niacinOrNiacinamide
def minerals (x : Daily) := x.calcium && x.phosphorus && x.iron && x.iodine
def completeFood (x : Daily) :=
  70000 ≤ x.highQualityProteinMilligrams && 900 ≤ x.calories && vitamins x && minerals x

theorem nutrient_requirements (x : Daily) :
    completeFood x = true ↔ 70000 ≤ x.highQualityProteinMilligrams ∧
      900 ≤ x.calories ∧ vitamins x ∧ minerals x := by simp [completeFood,and_assoc]

inductive Product where
  | pantry (productOrDerivative : Pantry)
  | dairy
  | similarMilkDrink (containsMilk requiresMilk : Bool)
  | drink (item : Bottle)
  | formula (description : Formula)
  | enrichedTraditionalFood | otherListedBy1602
  | medicine | medicinalCannabis | cannabis | excludedBy1602
  -- Covered forms sold, labeled or otherwise classified as a
  -- supplement. Quantities and federal minima use recommended intake.
  | supplement (recommendedDaily : Daily)
  | unclassified
  deriving ToJson, FromJson, Repr

def foodProduct : Product → Option Bool
  | .pantry _ | .dairy | .enrichedTraditionalFood | .otherListedBy1602 => some true
  | .similarMilkDrink contains needs => if contains && needs then some true else none
  | .drink d => some (d == .ordinary)
  | .formula x => if infant x then some true else none
  | .medicine | .medicinalCannabis | .cannabis | .excludedBy1602 => some false
  | .supplement x => some (completeFood x)
  | .unclassified => none

theorem formula_routes (x : Formula) :
    (foodProduct (.formula x) = some true ↔ infant x) ∧
    (¬infant x → foodProduct (.formula x) = none) := by simp [foodProduct]


-- Paragraph (c)(3) describes the effect of the amendment. It
-- supplies no third exclusion of an otherwise eligible product.
def exclusionGrounds : Product → List Nat
  | .medicine => [8]
  | .medicinalCannabis => [8]
  | .cannabis => [9]
  | .supplement daily => if completeFood daily then [] else [8]
  | _ => []

theorem exclusions_only (p : Product) (i : Nat) (h : i ∈ exclusionGrounds p) :
    (i = 8 ∨ i = 9) ∧ foodProduct p = some false := by
  cases p <;> simp [exclusionGrounds,foodProduct] at * <;> grind

theorem no_third_category (p : Product) : 10 ∉ exclusionGrounds p := by
  intro hit; have := (exclusions_only p 10 hit).1; omega

def foodChecks (p : Product) : Lists.Evidence :=
  let facts : Bool × Bool × Bool × Bool := match p with
    | .pantry _ => (true,false,false,false)
    | .dairy => (false,true,false,false)
    | .similarMilkDrink a b => (false,a && b,false,false)
    | .drink k => (false,false,k == .ordinary,false)
    | .formula x => (false,false,false,infant x)
    | _ => (false,false,false,false)
  ⟨some true,.checks [(2,some facts.1),(3,some facts.2.1),(4,some facts.2.2.1),(5,some facts.2.2.2)]⟩

theorem listed_inclusion (p : Product)
    (h : Lists.read (.logic .includeAny) [2,3,4,5] (foodChecks p) = .resolved (.test .included)) :
    foodProduct p = some true := by
  have localFact := (Lists.valid_inference ..).mp h
  have entailed := (Lists.selected ..).mpr localFact.2.2.2
  cases p <;> simp [foodProduct,foodChecks,Lists.select,(Lists.one_way _).1] at *
  all_goals grind
end TaxLaw.Dine
