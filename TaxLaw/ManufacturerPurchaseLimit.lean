import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open California
/-! One transaction, including a rental payment when both lease tests
hold. Prior purchases are for the applicable individual or combined
reporting group in the same calendar year. Industry is 2012 NAICS. -/
inductive Purpose where
 | processIncludingRequiredPackaging
 | rawMaterialStorage (onProcessPremises : Bool)
 | research174 | maintainMeasureRepairTestProcessOrResearch
 | produceElectricity | gridDistributionOrStorage | transmission
 | contractorIntegralOrResearchStorageForQualifiedPerson (power : Bool)
 | finishedGoodsWarehouse | other
 deriving Repr,ToJson,FromJson

def productivePurpose (newer : Bool) : Purpose → Bool
 | .rawMaterialStorage onsite => onsite
 | .produceElectricity | .gridDistributionOrStorage => newer
 | .contractorIntegralOrResearchStorageForQualifiedPerson power => !power || newer
 | .transmission | .finishedGoodsWarehouse | .other => false
 | _ => true

structure Machinery where
 day : Date
 equipment : Retail.Equipment
 purpose : Purpose
 taxableConsideration : Nat
 continuingSaleAndPurchaseIfLease : Option Bool
 applianceRepairOrReplacementPart : Bool
 stateTaxLifeAtLeastOneYear : Bool
 immediateDeduction17201And17255Or24356 : Bool
 deriving Repr,ToJson,FromJson

def usefulYear (x : Machinery) := x.immediateDeduction17201And17255Or24356 || x.stateTaxLifeAtLeastOneYear
def normalizeLife (x : Machinery) :=
 let asset := match x.equipment.kind with
   | .consumable _ => Retail.EquipmentKind.consumable (if usefulYear x then 12 else 0)
   | k => k
 {x.equipment with kind:=asset}

def pre2018Industry (k : Nat) :=
 (3111≤k && k≤3399) || k==541711 || k==541712

def equipmentWindow (d : Date) := 20140701≤d.stamp && d.stamp<20300701
def activityAtDate (x : Machinery) :=
 let later := decide (2018≤x.day.year)
 (later || pre2018Industry x.equipment.industry) && productivePurpose later x.purpose
def allowedAsset (x : Machinery) :=
 Retail.qualified (normalizeLife x) && activityAtDate x &&
 (!x.applianceRepairOrReplacementPart || usefulYear x) && x.continuingSaleAndPurchaseIfLease != some false

def authorizedRate (date : Date) := if date.year<2017 then 41875 else 39375

structure RateLimit where
 eligibleBase : Nat
 unrelievedBase : Nat
 reductionPPM : Nat
 deriving Repr,DecidableEq,ToJson

def rateOnPart (x : Machinery) :=
 let p := Sales.partialBase x.taxableConsideration x.equipment.priorGroupCents
 RateLimit.mk p (x.taxableConsideration-p) (authorizedRate x.day)

def noReduction (x : Machinery) := RateLimit.mk 0 x.taxableConsideration 0
def reliefLimit (x : Machinery) :=
 if !x.day.valid then none else
 some (if equipmentWindow x.day && allowedAsset x then rateOnPart x else noReduction x)

def Limited (x : Machinery) (v : RateLimit) :=
 v.eligibleBase+v.unrelievedBase=x.taxableConsideration ∧
 v.eligibleBase=min (20000000000-x.equipment.priorGroupCents) x.taxableConsideration ∧
 v.reductionPPM=authorizedRate x.day

theorem annual_group_maximum (x : Machinery) (v : RateLimit) :
 reliefLimit x=some v ↔ x.day.valid ∧
 ((equipmentWindow x.day ∧ allowedAsset x ∧ Limited x v) ∨
  (¬(equipmentWindow x.day ∧ allowedAsset x) ∧ v=noReduction x)) := by
 cases v
 simp [Limited,reliefLimit,rateOnPart,Sales.partialBase];grind

def batteryStorage (transmit : Bool) : Machinery :=
 ⟨⟨2025,12,1⟩,{Cases.tool with industry:=221122, priorGroupCents:=19999960000},
   if transmit then .transmission else .gridDistributionOrStorage,90000,none,false,true,false⟩

theorem electricity_and_limit :
 reliefLimit (batteryStorage false)=some ⟨40000,50000,39375⟩ ∧
 reliefLimit (batteryStorage true)=some ⟨0,90000,0⟩ := by decide +kernel
end TaxLaw.SaleExemptionsLaw
