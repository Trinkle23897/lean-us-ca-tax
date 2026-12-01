import TaxLaw.CheckCorporateSalesDates
import TaxLaw.BuildingEnergyLimit

namespace TaxLaw.CheckCorporate.EnergyInvestmentDates
open Lean StatutoryCheck
open California (Date)

namespace Charging

structure Facts where
  construction : Date
  service : Date
  lowIncomeOrNonUrbanTract : Bool
  qualifyingItemInstalledAtHomeOrForBusiness : Bool
  depreciable : Bool
  projectPWA : Bool
  itemCostNetOf179 : Nat
  deriving Repr, ToJson, FromJson

def enhanced (x : Facts) := x.construction.stamp < 20230129 || x.projectPWA
def cap (x : Facts) := if x.depreciable then 100000 else 1000
def percent (x : Facts) := if x.depreciable && !enhanced x then 6 else 30

def valid (x : Facts) : Bool :=
  x.construction.valid && x.service.valid && x.construction.stamp ≤ x.service.stamp

def missing := "Date of installation project construction and placement in service"

def result (x : Facts) : Nat :=
  min (cap x) ((percent x * x.itemCostNetOf179 + 50) / 100)

def Terms (x : Facts) (z : Nat) : Prop :=
  let basic := (x.itemCostNetOf179 * percent x + 50) / 100
  z ≤ cap x ∧ z ≤ basic ∧ (z = cap x ∨ z = basic)

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  simp only [result,Terms,Nat.mul_comm]; omega

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (x.service.stamp ≤ 20260630 && x.service.year == 2025 &&
      x.lowIncomeOrNonUrbanTract && x.qualifyingItemInstalledAtHomeOrForBusiness) (x.depreciable && enhanced x) (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (x.qualifyingItemInstalledAtHomeOrForBusiness ∧ x.lowIncomeOrNonUrbanTract ∧
      x.service.year = 2025 ∧ x.service.stamp < 20260631) (x.depreciable ∧ enhanced x) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp; grind) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2024,2,1⟩,⟨2025,9,1⟩,true,true,true,false,18000⟩


end Charging


namespace Home

structure Facts where
  acquiredForResidence : Date
  acquiredFromBuilderOrManufacturer : Bool
  inUS : Bool
  completedAfterEnactment : Bool
  multifamily : Bool
  energyStar : Bool
  zeroEnergyReady : Bool
  prevailingWage : Bool
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  x.acquiredForResidence.valid

def missing := "Residential acquisition date"

def result (x : Facts) : Nat :=
  (if x.zeroEnergyReady then 1000 else 500) *
    (if !x.multifamily || x.prevailingWage then 5 else 1)

def Terms (x : Facts) (z : Nat) : Prop :=
  if x.multifamily ∧ ¬ x.prevailingWage then
    z = (if x.zeroEnergyReady then 1000 else 500)
  else z = (if x.zeroEnergyReady then 5000 else 2500)

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  cases a : x.zeroEnergyReady <;> cases b : x.multifamily <;>
    cases c : x.prevailingWage <;> simp [result,Terms,a,b,c,eq_comm]

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (x.acquiredForResidence.year == 2025 && x.acquiredForResidence.stamp ≤ 20260630 &&
      x.acquiredFromBuilderOrManufacturer && x.inUS && x.completedAfterEnactment &&
      (x.energyStar || x.zeroEnergyReady)) (x.multifamily && x.prevailingWage) (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (x.acquiredFromBuilderOrManufacturer ∧ x.inUS ∧ x.completedAfterEnactment ∧
      (x.zeroEnergyReady ∨ x.energyStar) ∧ x.acquiredForResidence.year = 2025 ∧
      x.acquiredForResidence.stamp ≤ 20260630) (x.multifamily ∧ x.prevailingWage) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp; grind) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,12,30⟩,true,true,true,true,true,false,false⟩


end Home


namespace Building

open IncomeDeductionsLaw
structure Result where
  beganWithinWindow : Bool
  statutoryCents : Nat
  form7205Cents : Nat
  reconcileDifference : Bool
  deriving Repr, DecidableEq, ToJson

def valid (x : EnergyProject) : Bool :=
  x.taxYear == 2025 && x.constructionBegins.valid && x.installationBegins.valid && x.placed.valid &&
    x.constructionBegins.stamp ≤ x.placed.stamp && x.installationBegins.stamp ≤ x.placed.stamp &&
    x.soleOwnerOrDesignerAndPriorDeductionsVerified

def missing := "Service, installation, construction and prior §179D deductions for the 2025 claim"

def result (x : EnergyProject) : Result :=
  ⟨x.constructionBegins.stamp ≤ 20260630, energyExpense x, formExpense x, energyExpense x != formExpense x⟩

def Terms (x : EnergyProject) (z : Result) : Prop :=
  (z.beganWithinWindow ↔ x.constructionBegins.stamp ≤ 20260630) ∧
  (if ¬z.beganWithinWindow ∨ ¬buildingDeductionAvailable x then z.statutoryCents = 0
   else z.statutoryCents = min (room179D x)
     (if designer x then min x.allocatedCents x.propertyCents else x.propertyCents)) ∧
  z.form7205Cents = formExpense x ∧ (z.reconcileDifference ↔ z.form7205Cents ≠ z.statutoryCents)

theorem effect (x : EnergyProject) (z : Result) : result x = z ↔ Terms x z := by
  have closed := energy_sunset x
  cases z
  simp [Terms,result,energyExpense,allowableEnergy] at *
  grind

def run (x : EnergyProject) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : EnergyProject) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : EnergyProject) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees {(upgradeSample true) with prior := [⟨2022,false,100000⟩]}


end Building


namespace Hydrogen

structure Facts where
  construction : Date
  service : Date
  produced : Date
  kg : Nat
  gramsCO2ePerKg : Nat
  ownerProducedInUSOrPossession : Bool
  ordinaryBusinessForSaleOrUse : Bool
  verifiedByUnrelatedParty : Bool
  credit45QEverAllowed : Bool
  elected48Instead : Bool
  projectPWA : Bool
  laterRepairWages : Bool
  deriving Repr, ToJson, FromJson

def openPeriod (x : Facts) :=
  x.construction.stamp < 20280101 && x.service.stamp + 100000 > x.produced.stamp
def labor (x : Facts) := x.projectPWA || (x.construction.stamp < 20230129 && x.laterRepairWages)
def rate (g : Nat) := if g < 450 then 637 else if g < 1500 then 213 else if g < 2500 then 159 else 127

def valid (x : Facts) : Bool :=
  salesYear x.produced && x.service.valid && x.construction.valid &&
    x.construction.stamp ≤ x.service.stamp && x.service.stamp ≤ x.produced.stamp

def missing := "Original service, beginning of construction and 2025 production dates"

def result (x : Facts) : Nat :=
  rate x.gramsCO2ePerKg * x.kg * (if labor x then 5 else 1)

def Terms (x : Facts) (z : Nat) : Prop :=
  let kg := if labor x then x.kg * 5 else x.kg
  let g := x.gramsCO2ePerKg
  (g ≥ 2500 ∧ z = kg * 127) ∨ (1500 ≤ g ∧ g < 2500 ∧ z = kg * 159) ∨
  (450 ≤ g ∧ g < 1500 ∧ z = kg * 213) ∨ (g < 450 ∧ z = kg * 637)

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  unfold result Terms rate
  split <;> grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (openPeriod x && x.ownerProducedInUSOrPossession && x.ordinaryBusinessForSaleOrUse &&
      x.verifiedByUnrelatedParty && !x.credit45QEverAllowed && !x.elected48Instead && x.gramsCO2ePerKg ≤ 4000) (labor x) (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination (x.ownerProducedInUSOrPossession ∧ x.ordinaryBusinessForSaleOrUse ∧ x.verifiedByUnrelatedParty ∧
       ¬x.credit45QEverAllowed ∧ ¬x.elected48Instead ∧ x.gramsCO2ePerKg ≤ 4000 ∧
       x.construction.stamp < 20280101 ∧ x.produced.stamp < x.service.stamp + 100000)
      (x.projectPWA ∨ x.construction.stamp < 20230129 ∧ x.laterRepairWages) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [openPeriod]; grind) (by simp [labor]) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2024,1,1⟩,⟨2025,1,1⟩,⟨2025,9,1⟩,1000,450,true,true,true,false,false,true,true⟩
theorem breakpoint : rate 449 = 637 ∧ rate 450 = 213 ∧ rate 1500 = 159 ∧ rate 2500 = 127 := by decide +kernel

end Hydrogen


namespace Chips

structure Facts where
  construction : Date
  service : Date
  semiconductorFacility : Bool
  integralNonOffice : Bool
  tangibleDepreciableOrAmortizable : Bool
  builtOrOriginalUser : Bool
  foreignEntityOfConcern : Bool
  applicableTransactionThisYear : Bool
  basis : Nat
  rehabAndPreActExcluded : Nat
  deriving Repr, ToJson, FromJson

def eligible (x : Facts) :=
  x.construction.stamp ≤ 20261231 && x.semiconductorFacility && x.integralNonOffice &&
    x.tangibleDepreciableOrAmortizable && x.builtOrOriginalUser &&
    !x.foreignEntityOfConcern && !x.applicableTransactionThisYear

def valid (x : Facts) : Bool :=
  x.construction.valid && x.service.valid && x.construction.stamp ≤ x.service.stamp &&
    2025 ≤ x.service.year && x.service.year ≤ 2026 && x.rehabAndPreActExcluded ≤ x.basis

def missing := "Qualifying basis components and 2025 or 2026 service date"

def result (x : Facts) : (Nat × Nat) :=
  (x.service.year, (x.basis-x.rehabAndPreActExcluded) *
    (if x.service.stamp > 20251231 then 35 else 25))

def Terms (x : Facts) (z : (Nat × Nat)) : Prop :=
  z.1 = x.service.year ∧
    if x.service.stamp ≤ 20251231 then z.2 = 25*(x.basis-x.rehabAndPreActExcluded)
    else z.2 = 35*(x.basis-x.rehabAndPreActExcluded)

theorem effect (x : Facts) (z : (Nat × Nat)) : result x = z ↔ Terms x z := by
  cases z; simp [result,Terms]; grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess (eligible x) (x.service.stamp > 20251231) (result x))

def Law (x : Facts) (y : Outcome (Nat × Nat)) :=
  Supported (valid x) missing
    (Determination (x.construction.stamp ≤ 20261231 ∧ x.semiconductorFacility ∧ x.integralNonOffice ∧
        x.tangibleDepreciableOrAmortizable ∧ x.builtOrOriginalUser ∧
        ¬x.foreignEntityOfConcern ∧ ¬x.applicableTransactionThisYear) (x.service.stamp > 20251231) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome (Nat × Nat)) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp [eligible,and_assoc]) (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2024,1,1⟩,⟨2025,12,31⟩,true,true,true,true,false,false,1000000,200000⟩


end Chips


namespace IndustrialLimit

structure Facts where
  revocationDate : Date
  revokedUnder48Ce3C : Bool
  creditAllocated : Nat
  deriving Repr, ToJson, FromJson

def valid (x : Facts) : Bool :=
  salesYear x.revocationDate

def missing := "2025 certificate revocation date"

def result (x : Facts) : Nat :=
  if x.revocationDate.stamp ≥ 20250704 then 0 else x.creditAllocated

def Terms (x : Facts) (z : Nat) : Prop :=
  (x.revocationDate.stamp < 20250704 ∧ z = x.creditAllocated) ∨
    (x.revocationDate.stamp ≥ 20250704 ∧ z = 0)

theorem effect (x : Facts) (z : Nat) : result x = z ↔ Terms x z := by
  unfold result Terms
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess x.revokedUnder48Ce3C (x.revocationDate.stamp < 20250704) (result x))

def Law (x : Facts) (y : Outcome Nat) :=
  Supported (valid x) missing
    (Determination x.revokedUnder48Ce3C (x.revocationDate.stamp < 20250704) (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Nat) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines Iff.rfl (by simp) (effect x) y

def regime : Rule := rule Law run agrees ⟨⟨2025,7,4⟩,true,4000000⟩


end IndustrialLimit

end TaxLaw.CheckCorporate.EnergyInvestmentDates
