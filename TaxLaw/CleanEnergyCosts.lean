import TaxLaw.ReadingEveryParagraph
import TaxLaw.HomeEnergy
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

-- One physical system. Monetary inputs are whole USD, capacity is W or Wh.
inductive SystemD where
  | solarElectric
  | solarWater (solarHeatBps : Nat) (srccOrEndorsedCertificate : Bool)
  | fuelCell (watts : Nat) (electrochemical : Bool) (electricEfficiencyBps : Nat)
  | windTurbine
  | geothermal (groundOrWaterHeatingOrCooling : Bool) (energyStarWhenInstalled : Bool)
  | storage (wattHours : Nat)
  deriving ToJson,FromJson,Repr,DecidableEq

def SystemD.index : SystemD → Nat
 | .solarElectric => 1 | .solarWater .. => 2 | .fuelCell .. => 3
 | .windTurbine => 4 | .geothermal .. => 5 | .storage .. => 6

def SystemD.watts : SystemD → Nat
 | .fuelCell w .. => w | _ => 0

inductive HousingInterest where
 | direct
 | cooperative (tenantStockholder216 : Bool) (share whole : Nat)
 | condominium (memberOwnsUnit : Bool) (association528cExceptE : Bool)
               (substantiallyAllResidential : Bool) (share whole : Nat)
 deriving Repr,ToJson,FromJson,DecidableEq

def HousingInterest.ratio : HousingInterest → Nat × Nat
 | .direct => (1,1)
 | .cooperative tenant n d => (if tenant then n else 0,d)
 | .condominium member association used n d => (if member && association && used then n else 0,d)

def HousingInterest.supported : HousingInterest → Bool
 | .direct => true
 | .cooperative _ n d | .condominium _ _ _ n d => 0<d && n≤d

-- Separate the purchase and onsite costs from the excluded costs *within*
-- those amounts. For common property these amounts precede the ownership split.
structure ImprovementCosts where
  system : Nat
  onsiteOriginal : Nat
  connections : Nat
  poolHotTubOrOtherFunction : Nat
  priceAdjustmentsAndExcludedSubsidies : Nat
  interest : HousingInterest
  nonbusinessBps : Nat
  deriving Repr,ToJson,FromJson

def ImprovementCosts.net (c : ImprovementCosts) :=
  c.system+c.onsiteOriginal+c.connections-c.poolHotTubOrOtherFunction-c.priceAdjustmentsAndExcludedSubsidies

def ImprovementCosts.share (c : ImprovementCosts) : Nat × Nat :=
  let (n,d) := c.interest.ratio
  let use := if c.nonbusinessBps<8000 then c.nonbusinessBps else 10000
  (c.net*n*use, d*10000)

def roundedRatio (v : Nat × Nat) := (2*v.1+v.2)/(2*v.2)

-- Joint occupancy is an expenditure limit, followed by the fuel-cell
-- credit limit. For costs n/d and another occupant's USD a, the claimant's
-- fraction of all eligible cost is n/(n+d*a).
def allocatedFuel (cost : Nat × Nat) (watts others : Nat) : Nat × Nat :=
  let denom := cost.1+cost.2*others
  if 1667*watts*cost.2 < 500*denom then (1667*watts*cost.1,500*denom) else cost

structure CleanUnit where
  property : SystemD
  dwellingUSResidential : Bool
  principal121 : Bool
  originalQualifiedEquipment : Bool
  incorporatedIntoRoof : Bool
  originalInstallationDone : Date
  newStructureFirstUse : Option Date
  placedInService : Date
  costs : ImprovementCosts
  othersFuelCostsSameHome : Option Nat
  carryFrom2024 : Nat
  section26RoomAfterOtherCredits : Nat
  deriving ToJson,FromJson,Repr

def spentOn (u : CleanUnit) := u.newStructureFirstUse.getD u.originalInstallationDone
def cleanRate (year : Nat) := if year<2017 then 0 else if year=2020 || year=2021 then 26 else 30

def cleanRecord (u : CleanUnit) :=
  let c := u.costs
  u.originalInstallationDone.valid && (spentOn u).valid && u.placedInService.valid &&
  u.originalInstallationDone.stamp ≤ (spentOn u).stamp &&
  u.originalInstallationDone.stamp ≤ u.placedInService.stamp &&
  c.interest.supported && c.nonbusinessBps ≤ 10000 &&
  c.poolHotTubOrOtherFunction + c.priceAdjustmentsAndExcludedSubsidies ≤ c.system+c.onsiteOriginal+c.connections

def installedD (x : CleanUnit) :=
  let specific := match x.property with
     | .solarWater percent certified => percent ≥ 5000 && percent ≤ 10000 && certified
     | .fuelCell w electrochemical bps =>
       x.principal121 && w≥500 && electrochemical && bps>3000 && bps≤10000
     | .geothermal ground standard => ground && standard
     | .storage wh => wh ≥ 3000
     | _ => true
  cleanRecord x && x.dwellingUSResidential && x.originalQualifiedEquipment && specific

def allocatedCostD (x : CleanUnit) :=
   let mine := x.costs.share
   if x.property.index  !=  3 then mine else
      (x.othersFuelCostsSameHome.map (allocatedFuel mine x.property.watts)).getD mine

def projectD (x : CleanUnit) :=
  if installedD x && (spentOn x).year==2025 then
    let (n,d) := allocatedCostD x
    let gross := roundedRatio (cleanRate x.placedInService.year*n,100*d)
    if x.property.index==3 then min gross x.property.watts else gross
  else 0

def currentOrCarry (x : CleanUnit) :=
   PersonalCredit.spend5695 x.section26RoomAfterOtherCredits 0 (x.carryFrom2024+projectD x)

def fuelOccupant (largerShare : Bool) : CleanUnit :=
  let own := if largerShare then 12000 else 8000
  ⟨.fuelCell 5000 true 3001,true,true,true,false,⟨2025,5,1⟩,none,⟨2025,5,1⟩,
     ⟨own,0,0,0,0,.direct,10000⟩,some (20000-own),0,4000⟩

theorem joint_fuel_example :
    roundedRatio (allocatedCostD (fuelOccupant true)) = 10002 ∧
    roundedRatio (allocatedCostD (fuelOccupant false)) = 6668 ∧
    projectD (fuelOccupant true) = 3001 ∧ projectD (fuelOccupant false) = 2000 := by decide +kernel

theorem fuel_ceiling (x : CleanUnit) (kind : x.property.index=3) :
    projectD x ≤ x.property.watts := by
  simp [projectD,kind]; split <;> omega

theorem old_carry_separate (x : CleanUnit) (late : (spentOn x).year>2025) :
    projectD x=0 ∧
    (currentOrCarry x).residentialAllowed+(currentOrCarry x).residentialCarry = x.carryFrom2024 := by
  have noCredit : projectD x=0 := by simp [projectD,show (spentOn x).year ≠ 2025 by omega]
  refine ⟨noCredit,?_⟩
  simpa [currentOrCarry,noCredit] using
    (PersonalCredit.energy_balance x.section26RoomAfterOtherCredits 0 x.carryFrom2024).2.2
end TaxLaw.HouseholdCreditsLaw
