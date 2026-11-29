import TaxLaw.BonusAndRegularRecovery
namespace TaxLaw.ExpenseLaw
open Lean
/-- Notice 2026-16 §4.02(3). For common control, percentages
    include attribution. Both lessees here are qualifying types. -/
inductive PlantUse where
  | own | intercompanyInConsolidatedGroup
  | commonPTE (lessorBP lesseeBP : Nat) (majorityOfYearIncludingClose : Bool)
  | ownedByLessorIndividualOrPTE (shareBP : Nat) (majorityOfYearIncludingClose : Bool)
  | otherLease
  deriving Repr, ToJson, FromJson

def attributedUse : PlantUse → Bool
 | .own | .intercompanyInConsolidatedGroup => true
 | .commonPTE lessor lessee period => period && lessor≥5000 && lessee≥5000
 | .ownedByLessorIndividualOrPTE l p => p && l≥5000
 | .otherLease => false

inductive Transformation where | manufacturing | refining | chemical | agricultural | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure PlantArea where
  use : PlantUse
  activity : Transformation
  substantialTransformation : Bool
  tangiblePersonalProduct : Bool
  sameBuildingFoodOrBeverageForRetail : Bool
  totalSpace : Nat
  integralSpace : Nat
  electDeMinimis : Bool
  deriving Repr, ToJson, FromJson

def industry (x : PlantArea) :=
 x.activity != .other && x.substantialTransformation && x.tangiblePersonalProduct &&
   !x.sameBuildingFoodOrBeverageForRetail

/-- Election enlarges the integral-use test alone. Remove
    independently ineligible areas before designating basis. -/
def treatedAsIntegral (x : PlantArea) :=
   if x.totalSpace=0 ∨ x.integralSpace>x.totalSpace then none
   else if !(industry x && attributedUse x.use) then some 0
   else if x.electDeMinimis && 20*x.integralSpace≥19*x.totalSpace then some x.totalSpace
   else some x.integralSpace

def OwnerUses : PlantUse → Prop
 | .own | .intercompanyInConsolidatedGroup => True
 | .commonPTE a b t => a≥5000 ∧ b≥5000 ∧ t
 | .ownedByLessorIndividualOrPTE b t => b≥5000 ∧ t
 | .otherLease => False

def IntegralProduction (x : PlantArea) :=
 OwnerUses x.use ∧ x.activity≠.other ∧ x.substantialTransformation ∧
 x.tangiblePersonalProduct ∧ ¬x.sameBuildingFoodOrBeverageForRetail

theorem qualifying_use_and_area (x : PlantArea) (v : Nat) :
 treatedAsIntegral x = some v ↔ 0<x.totalSpace ∧ x.integralSpace≤x.totalSpace ∧
   (¬IntegralProduction x → v=0) ∧
   (IntegralProduction x → ((x.electDeMinimis ∧ 100*x.integralSpace≥95*x.totalSpace) → v=x.totalSpace) ∧
      ((¬x.electDeMinimis ∨ 100*x.integralSpace<95*x.totalSpace) → v=x.integralSpace)) := by
  have uses : OwnerUses x.use ↔ attributedUse x.use := by
    cases x.use <;> simp [OwnerUses,attributedUse] <;> grind
  simp [treatedAsIntegral,industry,IntegralProduction,uses];grind

def chemicalArea (sqft : Nat) : PlantArea :=
   ⟨.commonPTE 5000 5000 true,.chemical,true,true,false,100,sqft,true⟩

theorem choose_whole_space :
    treatedAsIntegral (chemicalArea 95)=some 100 ∧
    treatedAsIntegral (chemicalArea 94)=some 94 ∧
    treatedAsIntegral {chemicalArea 95 with use:=.commonPTE 4999 5000 true}=some 0 := by decide +kernel
end TaxLaw.ExpenseLaw
