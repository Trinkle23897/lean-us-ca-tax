import TaxLaw.ExpenseRules
namespace TaxLaw.ExpenseLaw
open Lean
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def Gives (c : Code) (q : Question) (v : Reply) :=
   consequence (ask c q) = .effect v
theorem entered (c : Code) (q : Question) (v : Reply) :
    Gives c q v ↔ (findRule c q).result = some v := by
  change LiteralLaw.attach (program c) (some true) q = .effect v ↔ _
  rw [LiteralLaw.complete_effect]
  simp [program,library,ByText.Group.program,(findRule c q).correct v]
theorem liftRule {α : Type} (ctor : α → Reply) {v : α} {r : Option α}
   (ok : r = some v) : r.map ctor = some (ctor v) := by rw [ok];rfl
/-- Each constructor names an entire, single-sentence RTC
    section. The printed text and the effect use the same
    section number, subdivision and include/exclude operator.
    The caller establishes the background rule's priority
    and the applicable edition. -/
def Express.rule : Express → Code
 | .caSulfur => .caSulfur
 | .caFilmCost => .caFilmCost
 | .caQualifiedBusiness => .caQualifiedBusiness
 | .caMsaRollover => .caMsaRollover
 | .caHealth => .caHealth
 | .caNonitemizedGift => .caNonitemizedGift
 | .caCleanVehicle => .caCleanVehicle
 | .caEnergyBuilding => .caEnergyBuilding
 | .caRefinery => .caRefinery
 | .caSafetyEquipment => .caSafetyEquipment
 | .caFoodGift => .caFoodGift
 | .caDisasterCost => .caDisasterCost
 | .caInterestCarry => .caInterestCarry
 | .caRealEstateEarnings => .caRealEstateEarnings
 | .caBondDeferred => .caBondDeferred
 | .caForeignState => .caForeignState
 | .caAid => .caAid
 | .caReacquisition => .caReacquisition
 | .caParachute => .caParachute
 | .caIntangibleExclusion => .caIntangibleExclusion
 | .caGoodwill => .caGoodwill
 | .caConservation => .caConservation
 | .caLease => .caLease
 | .caEmployee => .caEmployee
 | .caInsurance => .caInsurance
 | .caRelatedLoss => .caRelatedLoss
 | .caHybrid => .caHybrid
 | .caPoliticalCost => .caPoliticalCost
 | .caMemberTrade => .caMemberTrade
 | .caMeals => .caMeals
 | .caPreferredSource => .caPreferredSource
 | .caCorpRealEstate => .caCorpRealEstate
 | .caCorpCarry => .caCorpCarry
 | .caReceiptMethod => .caReceiptMethod
 | .caUtilitySale => .caUtilitySale
 | .caAdvanceRent => .caAdvanceRent
 | .caResourceCost => .caResourceCost
 | .caLeasedProperty => .caLeasedProperty
 | .caInventory => .caInventory
 | .caDeferredPayments => .caDeferredPayments
 | .caRemicTransactions => .caRemicTransactions

theorem whole_reference_sentence (r : Express) :
    r.rule.words = [r.direction.text] := by
  cases r <;> decide +kernel

def referenceDecision (r : Express) (g : Option Bool) (x : AtPoint) :=
  consequence ⟨r.rule,g,.reference x⟩

theorem from_one_sentence (r : Express) (g : Option Bool) (x : AtPoint) :
  referenceDecision r g x =
    match g with
    | none => .review
    | some false => .outside
    | some true => .effect (.reference (resolvePoint r.direction x)) := by
  cases g with
  | none => rfl
  | some b =>
     cases b
     · rfl
     · cases r <;> rfl

theorem consequence_for_whole_body (r : Express) (g : Option Bool) (x : AtPoint) (v : Incorporation.Effect) :
   referenceDecision r g x=.effect (.reference v) ↔
      g=some true ∧ DirectiveEffect r.direction x v := by
  rw [from_one_sentence,←all_reference_branches]
  cases g with
  | none => simp
  | some b => cases b <;> simp

def referenceForms : List Express := [
 .caSulfur,.caFilmCost,.caQualifiedBusiness,.caMsaRollover,.caHealth,.caNonitemizedGift,
 .caCleanVehicle,.caEnergyBuilding,.caRefinery,.caSafetyEquipment,.caFoodGift,.caDisasterCost,
 .caInterestCarry,.caRealEstateEarnings,.caBondDeferred,.caForeignState,.caAid,
 .caReacquisition,.caParachute,.caIntangibleExclusion,.caGoodwill,.caConservation,.caLease,
 .caEmployee,.caInsurance,.caRelatedLoss,.caHybrid,.caPoliticalCost,.caMemberTrade,.caMeals,
 .caPreferredSource,.caCorpRealEstate,.caCorpCarry,.caReceiptMethod,.caUtilitySale,
 .caAdvanceRent,.caResourceCost,.caLeasedProperty,.caInventory,.caDeferredPayments,
 .caRemicTransactions]

theorem every_reference (r : Express) : r ∈ referenceForms := by
   cases r <;> decide +kernel

theorem section_count_by_regime :
   referenceForms.length=41 ∧
   (referenceForms.filter (fun r => r.direction.regime==.individual)).length=15 ∧
   (referenceForms.filter (fun r => r.direction.regime==.corporation)).length=26 := by decide +kernel
end TaxLaw.ExpenseLaw
