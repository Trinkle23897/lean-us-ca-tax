import TaxLaw.CreditLimit

namespace TaxLaw.PersonalCredit
open SourceReading Lean TaxCode.Individual

-- Whole-dollar expense and half-up return rounding.
def thirty (cost : Nat) := (3*cost+5)/10
def personalCost (net bps : Nat) :=
  if bps ≥ 8000 then net else (net*bps+5000)/10000

inductive BuildingWork where
  | insulation | window | door | audit
  | pump | biomass (heatRatingBps : Nat)
  | equipment | panel (amps : Nat) (enablesConcurrentEligibleItem : Bool)
  deriving Repr, ToJson, FromJson, DecidableEq

structure Retrofit where
  kind : BuildingWork
  inService : California.Date
  actualQualifiedExpenseExcludingSubsidies : Nat
  localInstallationLabor : Nat
  nonbusinessBps : Nat
  newUseInExistingUSResidence : Bool
  mainHome : Bool
  owner : Bool
  fiveYearLifeExpected : Bool
  performanceStandardsOrAuditAndReportMet : Bool
  qmidAndRequiredReporting : Bool
  deriving Repr, ToJson, FromJson

def envelope : BuildingWork → Bool
  | .insulation | .window | .door => true
  | _ => false

def allowedWork (j : Retrofit) :=
  j.inService.valid && j.inService.year == 2025 && j.nonbusinessBps ≤ 10000 &&
    j.newUseInExistingUSResidence && j.performanceStandardsOrAuditAndReportMet &&
    (j.kind == .insulation || j.kind == .audit || j.qmidAndRequiredReporting) &&
    (!envelope j.kind || (j.mainHome && j.owner && j.fiveYearLifeExpected)) &&
    match j.kind with
    | .audit => j.mainHome
    | .panel amps coupled => amps ≥ 200 && coupled
    | .biomass bps => bps ≥ 7500 && bps ≤ 10000
    | _ => true

def expenseC (j : Retrofit) :=
  if allowedWork j then
    let labor := if envelope j.kind || j.kind == .audit then 0 else j.localInstallationLabor
    personalCost (j.actualQualifiedExpenseExcludingSubsidies + labor) j.nonbusinessBps
  else 0

structure SavingsC where
  within1200 : Nat
  within2000 : Nat
  deriving Repr, ToJson, DecidableEq

-- Single occupant. One row per physical item, after offsets.
def retrofit (js : List Retrofit) : SavingsC :=
  let pool := fun k => thirty (((js.filter (·.kind == k)).map expenseC).sum)
  let door := (js.map fun j => if j.kind == .door then min 250 (thirty (expenseC j)) else 0).sum
  let machine := (js.map fun j => match j.kind with
      | .equipment | .panel .. => min 600 (thirty (expenseC j))
      | _ => 0).sum
  let heat := (js.map fun j => match j.kind with | .pump | .biomass .. => expenseC j | _ => 0).sum
  ⟨min 1200 (min 500 door + min 600 (pool .window) + pool .insulation + min 150 (pool .audit) + machine),
   min 2000 (thirty heat)⟩

def efficiency : Article "US:25C" := ⟨direct (fun _ => true) retrofit⟩

theorem separate_home_caps (js : List Retrofit) :
    (retrofit js).within1200 ≤ 1200 ∧ (retrofit js).within2000 ≤ 2000 :=
  ⟨Nat.min_le_left _ _, Nat.min_le_left _ _⟩

inductive Generator where
  | panel | hotWater (solarBps : Nat) (certified : Bool)
  | fuelCell (halfKw : Nat) (main : Bool) | wind | geothermal
  | battery (wattHours : Nat)
  deriving Repr, ToJson, FromJson

structure EnergyProject where
  installationDone : California.Date
  rebuiltFirstUse : Option California.Date
  paid : California.Date
  item : Generator
  netOfSubsidiesAndPoolIncludingEligibleLabor : Nat
  nonbusinessBps : Nat
  newUSResidentialEquipmentAndSpecificationsMet : Bool
  deriving Repr, ToJson, FromJson

def spendDate (p : EnergyProject) := p.rebuiltFirstUse.getD p.installationDone

def solarCosts (p : EnergyProject) : Nat × Nat :=
  if !p.newUSResidentialEquipmentAndSpecificationsMet || !(spendDate p).valid ||
      (spendDate p).year != 2025 || p.nonbusinessBps > 10000 then (0,0)
  else
    let q := personalCost p.netOfSubsidiesAndPoolIncludingEligibleLabor p.nonbusinessBps
    match p.item with
    | .hotWater b ok => (if b ≥ 5000 && b ≤ 10000 && ok then q else 0,0)
    | .battery capacity => (if capacity ≥ 3000 then q else 0,0)
    | .fuelCell n main => (0,if main then min (500*n) (thirty q) else 0)
    | _ => (q,0)

theorem prepay_does_not_lock (p : EnergyProject) (date : California.Date) :
    solarCosts {p with paid := date} = solarCosts p := rfl

def renewable (items : List EnergyProject) :=
  let parts := items.map solarCosts
  thirty (parts.map Prod.fst).sum + (parts.map Prod.snd).sum

structure EnergyUse where
  efficiencyAllowed : Nat
  efficiencyExpired : Nat
  residentialAllowed : Nat
  residentialCarry : Nat
  remainingRoom : Nat
  deriving Repr, ToJson, DecidableEq

def spend5695 (tax retrofitCredit cleanCredit : Nat) : EnergyUse :=
  let c := min retrofitCredit tax
  let d := min cleanCredit (tax-c)
  ⟨c,retrofitCredit-c,d,cleanCredit-d,tax-c-d⟩

def cleanEnergy : Article "US:25D" :=
  ⟨direct (fun _ : List EnergyProject × Nat × Nat => true)
    fun (items,roomAfterOtherCredits,validCarry) => spend5695 roomAfterOtherCredits 0 (validCarry+renewable items)⟩

theorem energy_balance (tax ec rc : Nat) :
    let r := spend5695 tax ec rc
    r.efficiencyAllowed + r.residentialAllowed + r.remainingRoom = tax ∧
    r.efficiencyAllowed + r.efficiencyExpired = ec ∧
    r.residentialAllowed + r.residentialCarry = rc := by simp only [spend5695]; omega

-- Both return adapters use newly constructed, homogeneous wage facts
-- without any credit ordering elections, AMT carry or foreign income.
def wageOnly (w : Nat) : Personal.Input :=
  let h : Household := {filing := .single,head := ⟨35,false⟩,wages := w}
  {base := {California.Examples.owner with 
                household := h, federalItemize := some false, californiaItemize := some false}}

def useFederal (r : Personal.Output) (amount : Nat) : Personal.Output :=
  let l := r.federal.line
  let u := {l with nonrefundableCredits := l.nonrefundableCredits+amount,
                   incomeTaxAfterCredits := l.incomeTaxAfterCredits-amount,
                   totalTax := l.totalTax-amount, netTax := l.netTax-amount}
  {r with federal := {r.federal with line := u},netTax := u.netTax + r.california.netTax}

theorem state_unchanged (r : Personal.Output) (n : Nat) :
    (useFederal r n).california = r.california ∧
    (useFederal r n).netTax = r.federal.line.netTax - n + r.california.netTax := ⟨rfl,rfl⟩

structure HomeClaim where
  income : Nat
  verifiedWageOnlySingle35NoCompetingCredits : Bool
  soleOccupantOneHomeSeparateItemsNoPanelElections : Bool
  renovations : List Retrofit
  projects : List EnergyProject
  carryFrom2024 : Nat
  deriving Repr, ToJson, FromJson
structure EnergyReturn where
  limits : SavingsC
  currentD : Nat
  used : EnergyUse
  -- Single property only. Do not attribute historic carries to it.
  -- Audit expenses may not themselves be capital improvements.
  currentPropertyBasisReduction : Option Nat
  owner : Personal.Output
  deriving Repr, ToJson

def claimHome (s : HomeClaim) : Except String EnergyReturn := do
  if !s.verifiedWageOnlySingle35NoCompetingCredits || !s.soleOccupantOneHomeSeparateItemsNoPanelElections ||
    s.renovations.any (fun r => !r.inService.valid || r.nonbusinessBps != 10000) ||
    s.projects.any (fun p => !p.paid.valid || !p.installationDone.valid || !(spendDate p).valid ||
      p.installationDone.stamp > (spendDate p).stamp || p.nonbusinessBps != 10000) then
    throw "Verify dates, separate items, certifications, sole use, valid carry, no business use, competing credits or panel timing elections"
  let t ← Personal.calculate (wageOnly s.income)
  let c := retrofit s.renovations
  let d := renewable s.projects
  let use := spend5695 t.federal.line.incomeTaxAfterCredits.toNat (c.within1200+c.within2000) (d+s.carryFrom2024)
  let credit := use.efficiencyAllowed+use.residentialAllowed
  let basis := if s.carryFrom2024 > 0 || use.residentialCarry > 0 ||
      s.renovations.any (·.kind == .audit) then none else some credit
  return ⟨c,d,use,basis,useFederal t credit⟩

def panels (endYear : Bool) (w : Nat := 100000) : HomeClaim :=
  let p : EnergyProject := ⟨if endYear then ⟨2025,12,31⟩ else ⟨2026,1,1⟩,
                              none,⟨2025,12,1⟩,.panel,30000,10000,true⟩
  let pump : Retrofit := ⟨.pump,⟨2025,6,1⟩,5500,1500,10000,true,true,true,true,true,true⟩
  let wall := {pump with kind := .insulation,actualQualifiedExpenseExcludingSubsidies := 4000,
                         qmidAndRequiredReporting := false}
  ⟨w,true,true,[wall,pump],[p],0⟩

set_option maxRecDepth 100000 in
theorem installed_not_invoice :
    (claimHome (panels true)).toOption.map (·.owner.netTax) = some 6311 ∧
    (claimHome (panels false)).toOption.map (·.owner.netTax) = some 15311 := by decide +kernel

end TaxLaw.PersonalCredit
