import TaxLaw.CheckAlternatives
import TaxLaw.AbilityRights
import TaxLaw.AbleProgram
import TaxLaw.SavingsAndRollovers

namespace TaxLaw.CheckFederalSavingsChanges
open Lean StatutoryCheck ExclusionLaw

structure Payment where
  owner : Disability
  cash : AbleCash
  deriving Repr, ToJson, FromJson

def accept (x : Payment) : Outcome Bool :=
  inYear x.owner.year (inYear x.cash.year (.ordinary
    (eligiblePerson x.owner && qualifiesCash x.cash == some true)))
def ableLaw (x : Payment) := thisYear x.owner.year (thisYear x.cash.year (fun y =>
  ∃ ok : Bool, (ok = true ↔ DisabilityTest x.owner ∧
    (x.cash.year = 2025 ∨ x.cash.year = 2026) ∧ AllowedCash x.cash) ∧ y = .ordinary ok))

theorem able_agrees (x : Payment) (y : Outcome Bool) : accept x = y ↔ ableLaw x y := by
  apply year_agrees
  apply year_agrees
  have h := onset_first x.owner
  have c := contributed_by x.cash true
  simp at c
  have t : (eligiblePerson x.owner && qualifiesCash x.cash == some true) = true ↔
      DisabilityTest x.owner ∧ (x.cash.year = 2025 ∨ x.cash.year = 2026) ∧ AllowedCash x.cash := by
    simp [h, c]
  simp only [← t]
  cases eligiblePerson x.owner && qualifiesCash x.cash == some true <;> simp <;> grind

def able := rule ableLaw accept able_agrees ⟨diagnosed 25 2025, extraContribution true⟩

structure Account where
  netOrdinaryAnd529 : Nat
  netAdditionalByEmployee : Nat
  noSpecifiedRetirementContributions : Bool
  compensation : Nat
  previousPovertyLine : Nat
  endValue : Nat
  deriving Repr, ToJson, FromJson

def employeeRoom (x : Account) := if x.noSpecifiedRetirementContributions then
    min x.netAdditionalByEmployee (min x.compensation x.previousPovertyLine) else 0
def tax (x : Account) : Outcome (Nat × Nat) :=
  let a := x.netOrdinaryAnd529 + x.netAdditionalByEmployee - (19000 + employeeRoom x)
  .ordinary (a, 6 * min a x.endValue)

def exciseLaw (x : Account) (y : Outcome (Nat × Nat)) :=
  let paid := x.netOrdinaryAnd529 + x.netAdditionalByEmployee
  let limit := 19000 + employeeRoom x
  ∃ excess, limit+excess = max limit paid ∧ y = .ordinary (excess, min (6 * excess) (6 * x.endValue))

theorem excise_agrees (x : Account) (y : Outcome (Nat × Nat)) : tax x = y ↔ exciseLaw x y := by
  have h (limit paid v : Nat) : limit+v = max limit paid ↔ v = paid - limit := by omega
  simp [tax, exciseLaw, h, eq_comm]

def excess := rule exciseLaw tax excise_agrees ⟨19800,7000,true,7200,15060,600⟩

theorem blocked_by_pension :
    accept ⟨diagnosed 26 2025, extraContribution true⟩ = .ordinary false ∧
    accept ⟨diagnosed 25 2025, extraContribution false⟩ = .ordinary false ∧
    tax ⟨19000,2000,false,6000,15060,1500⟩ = .ordinary (2000,9000) ∧
    tax ⟨19000,2000,true,6000,15060,1500⟩ = .ordinary (0,0) := by decide +kernel

open HouseholdCreditsLaw

structure Dollars where
  amount : Nat
  deriving DecidableEq, Repr, ToJson

def money (v : Nat) : Outcome Dollars := .ordinary ⟨v⟩
def saved (x : Contributions) := liftAnswer (saverAllowance x) money (.needs "8880 dates, persons and amounts")

def creditRule (x : Contributions) (v : Nat) :=
  let tentative := (PersonalCredit.saver (savingContext x)).toNat
  let capacity := x.remainingNonrefundableCapacity
  usable8880 x ∧ v ≤ tentative ∧ v ≤ capacity ∧ (v = capacity ∨ v = tentative)

def saverLaw (x : Contributions) := liftLaw (creditRule x) money (.needs "8880 dates, persons and amounts")
theorem saver_agrees (x : Contributions) (y : Outcome Dollars) : saved x = y ↔ saverLaw x y := by
  apply lift_agrees
  intro v
  simp [saverAllowance, creditRule]
  grind

def saver := rule saverLaw saved saver_agrees (transitionDistribution true)

inductive Report
  | section408i | section408l | section220h | section223h | section529d
  | section529Ad | section530h | section530Ai | excluded6724
  | form408oFailure | form408oOverstatement
  | employerNoticeDays | trusteeStatementDays | summaryDays
  deriving Repr, ToJson, FromJson, DecidableEq

structure Failure where
  kind : Report
  units : Nat
  reasonableCauseShown : Bool
  deriving Repr, ToJson, FromJson

structure Charge where
  penalty : Nat
  deficiencyProcedure : Bool
  deriving Repr, DecidableEq, ToJson

def charge (x : Failure) : Outcome Charge :=
  if x.kind == .section530Ai || x.kind == .excluded6724 then .outside
  else if x.reasonableCauseShown then .special ⟨0,false⟩
  else .ordinary ⟨x.units * (if x.kind == .form408oOverstatement then 100 else 50),false⟩

def chargeLaw (x : Failure) (y : Outcome Charge) :=
  if x.kind ≠ .section530Ai ∧ x.kind ≠ .excluded6724 then
    if x.reasonableCauseShown then y = .special ⟨0,false⟩
    else y = .ordinary ⟨50*x.units + (if x.kind = .form408oOverstatement then 50*x.units else 0),false⟩
  else y = .outside

theorem charge_agrees (x : Failure) (y : Outcome Charge) : charge x = y ↔ chargeLaw x y := by
  by_cases o : x.kind = .form408oOverstatement <;> simp [charge, chargeLaw, o] <;> grind

def notices := rule chargeLaw charge charge_agrees ⟨.trusteeStatementDays,3,false⟩

end TaxLaw.CheckFederalSavingsChanges
