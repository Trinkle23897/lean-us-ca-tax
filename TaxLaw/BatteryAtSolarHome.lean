import TaxLaw.ReadingEveryParagraph
import TaxLaw.EfficiencyImprovements
import TaxLaw.SiteSystems
import TaxLaw.DisabilityReturnComparison
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
-- A single full-year resident, age 35, with W-2 wages only and no competing
-- credits. Finished in 2025 at an existing, owned, principal residence. The
-- separate battery appraisal is a county input, independent of net cost.
structure OwnerSolar where
  wages : Nat
  batteryWh : Nat
  qualifiedCost : Nat
  countyBatteryValue : Nat
  storageForIsolatedActiveSolarElectricSystem : Bool
  separateRenovations : List ImproveHome
  carryFrom2024 : Nat
  soleOccupantDisjointCostsNoOtherTaxItems : Bool
  deriving Repr,FromJson,ToJson

structure EnergyAndAssessment where
  credit25C : Nat
  unused25C : Nat
  year25D : Nat
  used25D : Nat
  toNextYear25D : Nat
  excludedAsNewConstructionCents : Nat
  batteryValueOutside73Cents : Nat
  returns : AfterCredit
  deriving Repr,ToJson,DecidableEq

def countyStorage (h : OwnerSolar) : Build.Installation :=
  ⟨.solar h.storageForIsolatedActiveSolarElectricSystem false true .direct,
       h.countyBatteryValue,false,none⟩

def storageAtHome (h : OwnerSolar) : CleanUnit :=
  ⟨.storage h.batteryWh,true,true,true,false,⟨2025,3,20⟩,none,⟨2025,3,20⟩,
    ⟨h.qualifiedCost,0,0,0,0,.direct,10000⟩,none,h.carryFrom2024,0⟩

def homeTaxes (h : OwnerSolar) : Option EnergyAndAssessment := do
  if !h.soleOccupantDisjointCostsNoOtherTaxItems || h.separateRenovations.any
       (fun x => !(recordC x && x.owns && x.mainHome && x.costsForThisDwelling.nonbusinessBps == 10000 &&
                x.costsForThisDwelling.interest == .direct && x.otherOccupantsShareIfOnlyItem.isNone))
    then none
  let original ← (Personal.calculate (PersonalCredit.wageOnly h.wages)).toOption
  let cap := PersonalCredit.retrofit (h.separateRenovations.map formC)
  let current := projectD (storageAtHome h)
  let usage := PersonalCredit.spend5695 original.federal.line.incomeTaxAfterCredits.toNat
                     (cap.within1200+cap.within2000) (current+h.carryFrom2024)
  let credit := usage.efficiencyAllowed+usage.residentialAllowed
  let tax := PersonalCredit.useFederal original credit
  let exempt := Build.excluded2025 (countyStorage h)
  return ⟨usage.efficiencyAllowed,usage.efficiencyExpired,current,usage.residentialAllowed,usage.residentialCarry,
     exempt,100*h.countyBatteryValue-exempt,
     ⟨credit,tax.federal.line.agi,tax.federal.line.netTax,tax.california.netTax,tax.netTax⟩⟩

def energyBill (key : String) (x : OwnerSolar) : Option (Resolution EnergyAndAssessment) :=
  if key=="US:25D" || key=="US:25C" then (homeTaxes x).map (fun y => .onlyWhen true y y) else none

def installStorage (wh : Nat) (partOfSolar : Bool) : OwnerSolar :=
  let circuit := lineBreakers true
  let machine : ImproveHome :=
    {circuit with item := .heatPump, placedOrAuditPaid:=⟨2025,6,1⟩,
                  technical:={ceeHighestNonAdvancedAtJanuary1:=true,coveredEnergySource:=true},
                  costsForThisDwelling:={circuit.costsForThisDwelling with system:=7500}}
  ⟨100000,wh,12000,8000,partOfSolar,[machine,circuit],0,true⟩

theorem two_independent_measures (q : OwnerSolar) (wh : Nat) (isolated : Bool) :
    projectD (storageAtHome {q with storageForIsolatedActiveSolarElectricSystem := isolated}) =
      projectD (storageAtHome q) ∧
    Build.excluded2025 (countyStorage {q with batteryWh:=wh})=Build.excluded2025 (countyStorage q) :=
    ⟨rfl,rfl⟩

def briefSolar (x : EnergyAndAssessment) : Nat × Nat × Nat × Int × Int :=
  (x.credit25C,x.used25D,x.excludedAsNewConstructionCents,x.returns.federalTax,x.returns.stateTax)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem new_storage_and_assessment :
  (homeTaxes (installStorage 2999 true)).map briefSolar = some (2600,0,800000,10855,5056) ∧
  (homeTaxes (installStorage 3000 true)).map briefSolar = some (2600,3600,800000,7255,5056) ∧
  (homeTaxes (installStorage 3000 false)).map briefSolar = some (2600,3600,0,7255,5056) :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem energy_tax_exact (k : String) (x : OwnerSolar) (v : EnergyAndAssessment) :
    resolve (energyBill k) x=some v ↔ permits (energyBill k) x v :=
  prescribed_effect (energyBill k) x v
end TaxLaw.HouseholdCreditsLaw
