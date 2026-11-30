import TaxLaw.ReadingEveryParagraph
import TaxLaw.AdvanceAtSale
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
inductive Classification30D where
  | van | sportUtility | pickup | ordinary
  deriving Repr,ToJson,FromJson,DecidableEq
def stickerLimit : Classification30D → Nat
  | .ordinary => 5500000
  | _ => 8000000

-- Disjoint, certified contributions to the numerator, all in the same
-- value unit. Distinct values avoid counting extraction and processing
-- of the same mineral twice.
structure BatteryValues where
  mineralsTotal : Nat
  extractedOrProcessedUS : Nat
  extractedOrProcessedFTA : Nat
  recycledNorthAmerica : Nat
  componentsTotal : Nat
  manufacturedOrAssembledNorthAmerica : Nat
  certifiedMinerals : Bool
  certifiedComponents : Bool
  entityOfConcernMinerals : Bool
  entityOfConcernComponent : Bool
  deriving ToJson,FromJson,Repr

def mineralValue (b : BatteryValues) :=
   b.extractedOrProcessedUS+b.extractedOrProcessedFTA+b.recycledNorthAmerica
def applicableShares (d : California.Date) : Option (Nat × Nat) :=
  if !d.valid || d.stamp<20230418 then none
  else match d.year with
  | 2023 => some (40,50)
  | 2024 => some (50,60)
  | 2025 => some (60,60)
  | 2026 => some (70,70)
  | _ => none

def sufficientValue (yes whole pct : Nat) :=
  whole>0 && yes≤whole && 100*yes≥whole*pct

structure FactoryReport where
  classification : Classification30D
  stickerCents : Nat
  originalUser : Bool
  factory : VehicleSpecifications
  breakdown : BatteryValues
  deriving Repr,ToJson,FromJson

def forbiddenMaterial (year : Nat) (r : FactoryReport) :=
  !deemedCell r.factory && ((year>2024 && r.breakdown.entityOfConcernMinerals) ||
    (year>2023 && r.breakdown.entityOfConcernComponent))

def batteryTests (date : California.Date) (r : FactoryReport) : Option (Bool × Bool) :=
  if deemedCell r.factory then some (true,true) else do
    let (m,c) ← applicableShares date
    let b := r.breakdown
    if mineralValue b>b.mineralsTotal || b.manufacturedOrAssembledNorthAmerica>b.componentsTotal then none
    return (b.certifiedMinerals && sufficientValue (mineralValue b) b.mineralsTotal m,
            b.certifiedComponents && sufficientValue b.manufacturedOrAssembledNorthAmerica b.componentsTotal c)

def batteryAmount (t : Bool × Bool) :=
  (if t.1 then 3750 else 0) + (if t.2 then 3750 else 0)

def eligibleNew (r : FactoryReport) (date : California.Date) :=
  r.originalUser && r.factory.northAmericanFinalAssembly && (plugVehicle r.factory || deemedCell r.factory) &&
    r.stickerCents ≤ stickerLimit r.classification && !forbiddenMaterial date.year r

def newCarGrant (date : California.Date) (r : FactoryReport) : Option Nat :=
  if eligibleNew r date then (batteryTests date r).map batteryAmount else some 0

def madeAtThreshold : FactoryReport :=
  ⟨.ordinary,5500000,true,batteryVehicle,⟨100,20,30,10,100,70,true,true,false,false⟩⟩

theorem defer_to_next_year :
    newCarGrant ⟨2025,12,31⟩ madeAtThreshold = some 7500 ∧
    newCarGrant ⟨2026,1,1⟩ madeAtThreshold = some 3750 ∧
    newCarGrant ⟨2025,12,31⟩ {madeAtThreshold with stickerCents:=5500001}=some 0 :=
    by decide +kernel

theorem one_component_or_both (t : Bool × Bool) :
    batteryAmount t=0 ∨ batteryAmount t=3750 ∨ batteryAmount t=7500 := by
  obtain ⟨m,c⟩ := t
  cases m <;> cases c <;> decide

theorem restricted_supply (d : California.Date) (x : FactoryReport) (h : forbiddenMaterial d.year x) :
    newCarGrant d x=some 0 := by simp [newCarGrant,eligibleNew,h]
end TaxLaw.HouseholdCreditsLaw
