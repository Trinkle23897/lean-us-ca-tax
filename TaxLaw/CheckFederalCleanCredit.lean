import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalCleanSystems

namespace TaxLaw.CheckFederalCleanCredit
open Lean StatutoryCheck

open CheckFederalEnergyCosts CheckFederalCleanSystems

structure Claim where
  individual : Bool
  period : Period
  homes : List Home
  unusedFromPrecedingYearCents : Nat
  limit26aCents : Nat
  allowableOtherSubpartCreditsCents : Nat
  deriving Repr, ToJson, FromJson

structure Balance where
  newCreditCents : Money
  usedAndBasisReductionCents : Money
  toNextYearCents : Money
  deriving Repr, DecidableEq, ToJson

def sufficient (h : Home) (u : System) :=
  !residential h.dwelling || !u.originalEquipment || !u.suppliesResidence ||
    (h.dwelling.existing || u.firstUseOfNewOrRebuiltStructure.isSome) &&
      (((spent u).valid && 2025 < (spent u).year) || reliable u)

def datesAndAmounts (x : Claim) :=
  x.period.valid && x.homes.all (fun h => h.systems.all (sufficient h))

def need := "核查各处住宅的安装、启用日期、技术规格、税年及支出分摊。"

def claimed (x : Claim) :=
  let earned := (x.homes.map (credit x.period)).sum
  let total := earned + cents x.unusedFromPrecedingYearCents
  let used := min total (cents (x.limit26aCents - x.allowableOtherSubpartCreditsCents))
  (⟨cash earned,cash used,cash (total-used)⟩ : Balance)

def creditBalance (x : Claim) (b : Balance) : Prop :=
  let value := (x.homes.map (aggregate x.period)).sum
  let total := value + cents x.unusedFromPrecedingYearCents
  let tax := cents (x.limit26aCents - x.allowableOtherSubpartCreditsCents)
  ∃ excess : Rat, excess = max 0 (total-tax) ∧
    b = ⟨cash value,cash (total-excess),cash excess⟩

theorem balance_exact (x : Claim) (b : Balance) : claimed x = b ↔ creditBalance x b := by
  have p : credit x.period = aggregate x.period := funext (credit_exact x.period)
  have spent (a t : Rat) : min a t = a - max 0 (a-t) := by grind
  have left (a v : Rat) : a - (a-v) = v := by grind
  simp [claimed,creditBalance,p,spent,left,eq_comm]

def run (x : Claim) : Outcome Balance :=
  if !x.individual then .outside
  else if !datesAndAmounts x then .needs need
  else .ordinary (claimed x)

def law (x : Claim) (y : Outcome Balance) : Prop :=
  (¬x.individual ∧ y = .outside) ∨
  (x.individual ∧ ((datesAndAmounts x ∧ ∃ b, creditBalance x b ∧ y = .ordinary b) ∨
    (¬datesAndAmounts x ∧ y = .needs need)))

theorem agrees (x : Claim) (y : Outcome Balance) : run x = y ↔ law x y := by
  simp [run,law,←balance_exact]
  grind

def installation (kind : Device) (paid : Nat) : System :=
  ⟨kind,true,true,⟨2025,12,31⟩,⟨2025,12,31⟩,none,amount paid⟩

def rooftop (occupyIn2026 : Bool) : Claim :=
  let d := { mainHome with existing := false }
  let solar := {installation .solarElectric 3000000 with
    firstUseOfNewOrRebuiltStructure := some (if occupyIn2026 then ⟨2026,1,1⟩ else ⟨2025,12,31⟩)}
  ⟨true,calendar,[⟨d,none,[solar]⟩],250000,450000,50000⟩

theorem first_use_and_next_year :
    run (rooftop false) = .ordinary ⟨⟨900000,1⟩,⟨400000,1⟩,⟨750000,1⟩⟩ ∧
    run (rooftop true) = .ordinary ⟨⟨0,1⟩,⟨250000,1⟩,⟨0,1⟩⟩ := by decide +kernel

def occupants (ownCents : Nat) : Home :=
  ⟨mainHome,some (2000000-ownCents),[installation (.fuelCell false 5000 .electrochemical 3100) ownCents]⟩

theorem instructions_joint_example :
    cash (credit calendar (occupants 1200000)) = ⟨300060,1⟩ ∧
    cash (credit calendar (occupants 800000)) = ⟨200040,1⟩ := by decide +kernel

theorem battery_and_linear_generator :
    technical true 2025 (.battery 2999) = false ∧
    technical false 2025 (.battery 3000) = true ∧
    technical true 2025 (.fuelCell true 999 .electromechanical 3001) = false ∧
    technical true 2025 (.fuelCell true 1000 .electromechanical 3000) = false ∧
    technical true 2025 (.fuelCell true 1000 .electromechanical 3001) = true ∧
    technical false 2025 (.fuelCell true 1000 .electromechanical 3001) = false := by decide +kernel

def clean : Rule := rule law run agrees (rooftop false)

end TaxLaw.CheckFederalCleanCredit
