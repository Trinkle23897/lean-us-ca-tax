import TaxLaw.Section179DEnergy
import TaxLaw.ProductionExpenses

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect Resolution)

-- RTC §§17201.4–5, 17257, 17257.2 and 17257.4 exclude entire
-- federal sections. This says nothing about alternative cost recovery.
def excludesFederalExpense (sectionId : String) (claimUnderThisSection : Bool) : List EstimateLine :=
  [taxLine claimUnderThisSection ("California excludes IRC §"++sectionId++" for personal income tax.") ++
     baseLine claimUnderThisSection 0]

structure EnergyRental where
  project : EnergyProject
  wages : Nat
  usAfterOrdinaryCosts : Nat
  stateAfterOrdinaryCosts : Nat
  separateBasisAndOtherDepreciationVerifiedNoSEorQBIorPreferences : Bool
  deriving Repr, ToJson, FromJson

structure EnergyReturn where
  deductionUS : Nat
  deductionCA : Nat
  agiUS : Int
  agiCA : Int
  taxUS : Int
  taxCA : Int
  both : Int
  deriving Repr, ToJson, DecidableEq

-- Full-year 2025 single California resident. Positive Schedule E
-- income and only wages otherwise. No other limitations, credits,
-- disposition or building-related items on either return.
def rentalEnergyYear (q : EnergyRental) : Option EnergyReturn := do
  let x := q.project
  let cents := energyExpense x
  guard (x.taxYear == 2025 && buildingDeductionAvailable x && !designer x &&
    (x.retro.isSome || x.certificate.planFullyImplemented) && cents == formExpense x && cents % 100 == 0 &&
    q.separateBasisAndOtherDepreciationVerifiedNoSEorQBIorPreferences)
  let deduction := cents / 100
  guard (q.wages ≥ 50000 && deduction ≤ q.usAfterOrdinaryCosts &&
     q.wages + max q.usAfterOrdinaryCosts q.stateAfterOrdinaryCosts ≤ 200000)
  let h : TaxCode.Individual.Household := {filing:=.single,head:={age:=35},wages:=q.wages}
  let facts : Personal.Input := {base:={Cases.baseline.base with household:=h}}
  let r ← (Personal.calculate (OrdinaryBase.post facts
     (q.usAfterOrdinaryCosts-deduction : Nat) q.stateAfterOrdinaryCosts 0 0)).toOption
  return ⟨deduction,0,r.federal.line.agi,r.california.worldAGI,r.federal.line.netTax,
          r.california.netTax,r.netTax⟩

def buildingYearRule (k : String) (r : EnergyRental) : Option (Resolution EnergyReturn) := do
  guard (k == "US:179D" || k == "17257.2")
  let result ← rentalEnergyYear r
  return .onlyWhen true result result

theorem buildingYear_cases (k : String) (r : EnergyRental) (v : EnergyReturn) :
    resolve (buildingYearRule k) r = some v ↔ permits (buildingYearRule k) r v :=
  prescribed_effect _ _ _

def buildingIncome (qualified : Bool) : EnergyRental :=
  ⟨upgradeSample qualified,85000,60000,59100,true⟩

theorem disputed_energy_base_suspends (q : EnergyRental)
    (issue : energyExpense q.project ≠ formExpense q.project) :
    rentalEnergyYear q = none := by
  have failed : (energyExpense q.project == formExpense q.project) = false := by simp [issue]
  simp [rentalEnergyYear,failed]
  intro _ impossible
  cases impossible

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem california_and_qualified_wage_rate :
    rentalEnergyYear (buildingIncome true) = some ⟨47000,0,98000,144100,13015,9156,22171⟩ ∧
    rentalEnergyYear (buildingIncome false) = some ⟨8800,0,136200,144100,21755,9156,30911⟩ :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
