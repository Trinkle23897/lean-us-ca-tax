import TaxLaw.WhereVehicleTaxIsDue
import TaxLaw.VehicleUse
namespace TaxLaw.RetailTransactionsLaw
open Lean
/-! §4053 operates *per article*. The camping attachment, chute, or
idle-reduction device cannot exempt an independently taxable chassis. -/
open SpecialExcise

deriving instance Repr, ToJson, FromJson, DecidableEq for SpecialExcise.Body

structure MountedMachinery where
 permanentIndustrialOperationUnrelatedToTransport : Bool
 purposeBuiltSolelyAsCarriageAndMount : Bool
 cannotCarryDifferentLoadsWithoutSubstantialModification : Bool
 deriving Repr, ToJson, FromJson

def dedicated (m : MountedMachinery) :=
 m.permanentIndustrialOperationUnrelatedToTransport &&
 m.purposeBuiltSolelyAsCarriageAndMount &&
 m.cannotCarryDifferentLoadsWithoutSubstantialModification

inductive VehicleDesign where
 | ordinary
 | camping (specifiedChassis : Bool) (primarilyLivingOrCamping : Bool)
 | seedFeedFertilizerBody (primarilyListedFarmTasks : Bool)
 | houseTrailer
 | ambulanceHearse
 | concrete (specifiedChassis : Bool) (processOrPrepare : Bool)
 | trash (trashContainerOnlyFreight : Bool) (permanentlyAffixableByDesign : Bool)
 | railroad (chassisOrBodyOfDualPurposeTrailer : Bool) (piggyback : Bool)
 | machinery (fixed : MountedMachinery)
 deriving Repr, ToJson, FromJson

def designClass : VehicleDesign → SpecialBody
 | .camping true true => .verifiedCamping
 | .seedFeedFertilizerBody true => .specifiedFarm
 | .houseTrailer => .house
 | .ambulanceHearse => .ambulanceOrHearse
 | .concrete true true => .mountedConcretePreparation
 | .trash true false => .removableTrashOnlyContainer
 | .railroad true false => .dualNotPiggyback
 | .machinery m => if dedicated m then .mobileMachinery else .none
 | _ => .none

def taxFreeArticle (x : VehicleDesign) := excludedBody (designClass x)

def physicalTests : VehicleDesign → Prop
 | .ordinary => False
 | .camping mount home | .concrete mount home => mount ∧ home
 | .seedFeedFertilizerBody farm => farm
 | .houseTrailer | .ambulanceHearse => True
 | .trash described permanent | .railroad described permanent => described ∧ ¬permanent
 | .machinery m => m.permanentIndustrialOperationUnrelatedToTransport ∧
     m.purposeBuiltSolelyAsCarriageAndMount ∧ m.cannotCarryDifferentLoadsWithoutSubstantialModification

theorem qualifying_vehicle_design (x : VehicleDesign) (v : Bool) :
 some (taxFreeArticle x) = some v ↔ (v ↔ physicalTests x) := by
 cases x <;> simp [taxFreeArticle,designClass,excludedBody,dedicated,physicalTests] <;> grind

inductive Equipment where
 | ordinary
 | idleDevice (tractorEngineSubstituteWhileStationary : Bool) (epaFindingWithConsultation : Bool)
 | insulation (rMilliPerInch : Nat)
 deriving Repr, ToJson, FromJson

def deviceExcluded : Equipment → Bool
 | .idleDevice x y => x && y
 | .insulation r => r ≥ 35000
 | .ordinary => false

theorem qualifying_device (x : Equipment) (v : Bool) :
 some (deviceExcluded x) = some v ↔
 (v ↔ x = .idleDevice true true ∨ ∃ r, x = .insulation r ∧ r ≥ 35000) := by
 cases x <;> simp [deviceExcluded] <;> grind

theorem tractor_test (gross both : Nat) :
 weighs gross both .tractor = false ↔ gross ≤ 19500 ∧ both ≤ 33000 := by
 simp [weighs]

def crane (ordinaryFreightPossible : Bool) : MountedMachinery :=
 ⟨true,true,!ordinaryFreightPossible⟩
end TaxLaw.RetailTransactionsLaw
