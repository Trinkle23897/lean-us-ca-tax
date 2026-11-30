import TaxLaw.CountyCommercialUtilities

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Levy

inductive SupplyItem where
  | foodOrIngredient | packaging | alcohol | cannabis | cannabisProduct
  | cigarette | electronic | tobacco | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure GroceryMeasure where
  levy : Surcharge
  item : SupplyItem
  alsoFoodByFirstDefinition : Bool
  controllingEdition : Option Bool
  courtFoundConflict : Bool
  courtUpheldMunicipalPower : Bool
  civilAction : Bool
  deriving Repr, ToJson, FromJson

namespace GroceryMeasure
def goods (x : GroceryMeasure) : Goods :=
  ⟨x.item== .foodOrIngredient || x.item== .packaging || x.alsoFoodByFirstDefinition,
   x.item== .alcohol || x.item== .cannabisProduct || x.item== .cigarette || x.item== .electronic || x.item== .tobacco,
   x.item== .cannabis⟩
def terms (x : GroceryMeasure) : Surcharge :=
  { x.levy with
    item:=x.goods
    competentCourtFoundStatutoryConflictAndValidMunicipalPower:=x.courtFoundConflict && x.courtUpheldMunicipalPower }
def regime (x : GroceryMeasure) : Option Grocery := do
  let p := x.terms
  guard (p.action.valid && p.protectedTermsImposedExtendedOrIncreased.valid &&
    p.protectedTermsImposedExtendedOrIncreased.stamp≤p.action.stamp && p.otherwiseSubjectAndNoDisputedClassification)
  let a := reportLevy false p
  let b := reportLevy true p
  if a==b then return a
  let revised ← x.controllingEdition
  return if revised then b else a
def applies (x : GroceryMeasure) := activeOn x.levy.action && x.levy.action.valid
def purpose (x : GroceryMeasure) : List EstimateLine :=
  let t := taxLine x.applies
  [t "Legislative findings.",t "Legislature intends to occupy the field.",t "Statewide concern extends to charter cities."]
def classify (x : GroceryMeasure) (rev : Bool) : List EstimateLine :=
  let b := x.applies && x.levy.action.year≥2023
  let t := fun g=>metTest (x.item==g)
  [metTest b,t .alcohol] ++ (if rev then [t .cannabis] else []) ++
  [t .cannabisProduct,t .cigarette,t .electronic,metTest (groceries rev x.goods),
   metTest (x.goods.statutoryAlcoholCannabisProductTobaccoCigaretteOrElectronic || (rev && x.goods.cannabisItself)),
   metTest x.terms.agencyOrItsElectorateLevyOrSupplyChainCharge,metTest (targeted rev x.terms),t .tobacco]
def conflict (x : GroceryMeasure) : List EstimateLine :=
  let p := x.terms
  let found := x.regime
  let b := found.any (·.prohibitionOnFace)
  let f := found.any (·.findingsTriggerTextOfF)
  let old := p.protectedTermsImposedExtendedOrIncreased.stamp
  let known := found.bind (·.administerTerminationUnderF)
  let t := metTest
  [taxLine b "Facial prohibition. Resolve municipal power separately." ++
     missingEstimate found.isNone "Check applicability and which definition governs.",
   t (preserved p),taxLine (b && 20180101<old && old<20180628) "Intermediate levy becomes inoperative.",
   t (p.generallyApplicableBroadRange && !p.usesGroceryClassificationForHigherRate),
   t p.generallyApplicableBroadRange,t (!p.usesGroceryClassificationForHigherRate),t p.part15Or16,
   t f ++ taxLine (f && p.cultivaGovernsPenalty) "Termination penalty barred by Cultiva La Salud." ++
      missingEstimate known.isNone "Resolve precedent before applying the administrative penalty.",
   t x.courtFoundConflict,t x.courtUpheldMunicipalPower]
def suit (x : GroceryMeasure) : List EstimateLine :=
  [taxLine x.civilAction "Priority in setting, hearing and determination.",
   taxLine x.civilAction "Exclusive venue in Sacramento County."]
end GroceryMeasure

def contestedFood (i : SupplyItem) : GroceryMeasure :=
  ⟨softDrink 2 true,i,true,none,true,true,true⟩

theorem grocery_rulings_split :
    (contestedFood .cannabis).regime=none ∧
    ({contestedFood .cannabis with controllingEdition:=some true} : GroceryMeasure).regime.map (·.prohibitionOnFace)=some false ∧
    (contestedFood .foodOrIngredient).regime.map (·.findingsTriggerTextOfF)=some true ∧
    (contestedFood .foodOrIngredient).regime.bind (·.administerTerminationUnderF)=some false :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
