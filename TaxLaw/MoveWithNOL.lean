import TaxLaw.MoveCarryover
namespace TaxLaw.MoveLoss
open Lean
open TaxCode.Individual

structure WagesAndLoss where
  residence : Change
  wagesDuringResidence : Nat
  californiaSourceWagesWhileAway : Nat
  otherWagesWhileAway : Nat
  adjustedCalifornia2024 : Int
  adjustedElsewhere2024 : Int
  /-- US citizen, single, age 35, one ordinary W-2, no other
      income, credits or all-year carryover adjustments. -/
  wageAndSourceFactsEstablished : Bool
  /-- General 2024 NOL only. Both regular and AMT world columns
      agree in both regimes, and the source amounts agree for CA
      AMT. No farm carryback, disaster or other special rules. -/
  originBalancesRestrictionsAndAMTConfirmed : Bool
  deriving ToJson, FromJson, Repr

def WagesAndLoss.here (q : WagesAndLoss) := q.wagesDuringResidence + q.californiaSourceWagesWhileAway
def WagesAndLoss.all (q : WagesAndLoss) := q.here + q.otherWagesWhileAway
def WagesAndLoss.balances (q : WagesAndLoss) := carry q.adjustedCalifornia2024 q.adjustedElsewhere2024

def admission (q : WagesAndLoss) (p : Prorated) :=
  let w := q.balances.1
  let c := p.total
  q.wageAndSourceFactsEstablished && q.originBalancesRestrictionsAndAMTConfirmed &&
    p.residentDays ≤ 365 && (p.residentDays ≠ 0 || q.wagesDuringResidence = 0) &&
    (p.residentDays < 365 || q.californiaSourceWagesWhileAway+q.otherWagesWhileAway = 0) &&
    c ≤ max w q.balances.2 &&
    -- Avoid an ambiguous partial absorption. No current net business
    -- income and no loss vintage requiring a second carryover.
    40000+w ≤ q.all && q.all ≤ 195000 &&
    5*w ≤ 4*(q.all-15750) && 10*c ≤ 9*q.here && 5706+c ≤ q.here

def claim (q : WagesAndLoss) (p : Prorated) : Personal.Input :=
  let h := {California.Examples.worker with wages := q.all, otherIncome := -(q.balances.1 : Int)}
  let src : California.Source := ⟨(q.here : Int)-p.total, 0⟩
  let loc := if p.residentDays = 365 then .resident else
    if p.residentDays = 0 then .nonresident src else California.Residence.partYear src
  let c := {California.Examples.resident 0 with residence := loc}
  {base := {California.Examples.owner with
              household := h, california := c,
              federalItemize := some false, californiaItemize := some false}}

structure Result where
  carryIfAlwaysResident : Nat
  carryIfAlwaysAway : Nat
  usedInCaliforniaSource : Prorated
  owner : Personal.Output
  deriving ToJson, Repr

def file (q : WagesAndLoss) : Except String Result := do
  let some n := residenceDays q.residence | throw "Invalid change of residence date"
  let (world,localLoss) := q.balances
  let p := prorate n world localLoss
  if !admission q p then
    throw "Resolve 2024 source, 2025 taxable wage allocation, NOL capacity or differing AMT bases"
  let tax ← Personal.calculate (claim q p)
  return ⟨world,localLoss,p,tax⟩

theorem separate_amounts (q : WagesAndLoss) (p : Prorated) (someAway : p.residentDays < 365) :
    let r := claim q p
    r.base.household.wages + r.base.household.otherIncome = (q.all:Int) - q.balances.1 ∧
    (r.base.california.residence.source?.map (·.agi)) = some ((q.here:Int)-p.total) := by
  simp only [claim,show p.residentDays ≠ 365 by omega,ite_false]
  split <;> simp [California.Residence.source?] <;> omega

theorem file_amounts (q : WagesAndLoss) (r : Result) (returned : file q = .ok r) :
    let p := r.usedInCaliforniaSource
    admission q p = true ∧ residenceDays q.residence = some p.residentDays ∧
    p = prorate p.residentDays q.balances.1 q.balances.2 ∧
    Personal.calculate (claim q p) = .ok r.owner := by
  unfold file at returned
  cases h : residenceDays q.residence with
  | none => simp [h,throw,throwThe] at returned
  | some n =>
    cases b : q.balances with
    | mk w a =>
      by_cases ok : admission q (prorate n w a) = true
      · cases tax : Personal.calculate (claim q (prorate n w a)) <;>
          simp [h,b,ok,tax,Bind.bind,Except.bind] at returned
        cases returned
        simp [ok,prorate] at *
        exact tax
      · simp [h,b,ok,throw,throwThe,Bind.bind,Except.bind,MonadExceptOf.throw] at returned

def elsewhere : WagesAndLoss := ⟨.noResidence,0,60000,40000,-3000,9000,true,true⟩
def allHere : WagesAndLoss := ⟨.allResident,100000,0,0,-3000,9000,true,true⟩
def moved (day : Nat) : WagesAndLoss :=
  ⟨.arrive ⟨2025,5,day⟩,50000,30000,20000,-3000,-3000,true,true⟩
end TaxLaw.MoveLoss
