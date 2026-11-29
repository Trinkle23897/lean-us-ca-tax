import TaxLaw.SourceReading
import TaxLaw.PersonalChecks

namespace TaxLaw.Uniform
open SourceReading Lean TaxCode.Individual

inductive Service
  | armedForces | federalGuard (coveredDuty : Bool)
  | publicHealthCommissioned | noaaCommissioned | other
  deriving Repr,DecidableEq,ToJson,FromJson

def uniformed : Service → Bool
  | .federalGuard d => d
  | .other => false
  | _ => true

inductive Source
  | uniform (service : Service) (federalRetiredPay : Bool)
  | survivor (dod1447To1455 namedOrSurviving : Bool)
  deriving Repr,DecidableEq,ToJson,FromJson

def eligible (survivor : Bool) : Source → Bool
  | .uniform s p => !survivor && uniformed s && p
  | .survivor dod named => survivor && dod && named

structure Claimed where
  year : Nat
  filing : Filing
  federalAGI : Int
  source : Source
  taxablePay : Nat

def threshold (f : Filing) : Int := if f == .mfj || f == .qss then 250000 else 125000
def active (survivor : Bool) (p : Claimed) :=
  p.year ≥ 2025 && p.year < 2030 && eligible survivor p.source
def over (p : Claimed) := decide (p.federalAGI > threshold p.filing)
def capped (p : Claimed) := min 20000 p.taxablePay
def excluded (p : Claimed) := if over p then 0 else capped p

def state (s : Bool) := checked (active s) over capped (fun _ => 0) excluded (fun _ _ => rfl)
def military : Article "CA:17132.9" := ⟨state false⟩
def survivor : Article "CA:17132.10" := ⟨state true⟩

theorem both_boundaries (p : Claimed) :
    excluded {p with federalAGI := threshold p.filing} = min 20000 p.taxablePay ∧
    excluded {p with federalAGI := threshold p.filing + 1} = 0 ∧
    active false {p with year := 2030} = false := by
  simp [excluded,over,capped,active]; omega

structure Retainer where
  uniformMemberOrFormer : Bool
  chapter73Reduction : Nat
  remainingOtherwiseTaxable : Nat
  pre1966Reductions : Nat
  deposits1438Or1452d : Nat
  recoveredEarlier : Nat
  deriving Repr,ToJson,FromJson

def unrecovered (x : Retainer) := x.pre1966Reductions + x.deposits1438Or1452d - x.recoveredEarlier
def reduced (x : Retainer) :=
  let cost := Pension.recover x.remainingOtherwiseTaxable (unrecovered x)
  (x.chapter73Reduction + cost.used,cost)

def deferrals : Article "US:122" := ⟨direct Retainer.uniformMemberOrFormer reduced⟩

theorem survivor_premium (x : Retainer) :
    (reduced x).1 + (reduced x).2.included = x.chapter73Reduction + x.remainingOtherwiseTaxable := by
  simp only [reduced,Pension.recover]; omega

structure Case where
  beforePay : Personal.Input
  kind : Source
  /-- Taxable pension after §72, §104 and §122. Include it once. -/
  pension : Nat
  oneClaimantAndNoOtherRetirementPay : Bool
  deriving Repr,ToJson,FromJson

structure Report where
  ceiling : Int
  stateExclusion : Nat
  owner : Personal.Output
  deriving Repr,ToJson

def plan (x : Case) (f : Filing) (agi : Int) :=
  let p := Claimed.mk 2025 f agi x.kind x.pension
  if active false p || active true p then excluded p else 0

theorem ineligible_source (x : Case) (f : Filing) (a : Int)
    (h : eligible false x.kind = false) (e : eligible true x.kind = false) :
    plan x f a = 0 := by simp [plan,active,h,e]

def calculate (x : Case) : Except String Report := do
  let r := x.beforePay
  let c := r.base.california
  let h := r.base.household
  if !x.oneClaimantAndNoOtherRetirementPay || c.residence.source?.isSome ||
    r.pension?.isSome || r.withdrawal.isSome || r.child.isSome ||
    h.pensions != 0 || c.adjustments.otherSubtractions != 0 then
    throw "Review overlapping military or survivor pensions and residency"
  let y := {r with base := {r.base with household := {h with pensions := x.pension}}}
  let p ← Personal.prepare y
  let agi := (Personal.agiSteps y (withScheduleCQbi p.h)).agi - p.events.excludedWages
  let used := plan x p.h.filing agi
  let ca := {c with adjustments := {c.adjustments with otherSubtractions := used}}
  let taxes ← Personal.calculate {y with base := {y.base with california := ca}}
  if taxes.federal.line.agi != agi then throw "Recheck the federal AGI used for the state limit"
  return ⟨threshold p.h.filing,used,taxes⟩

def retired (extra : Nat) : Case :=
  let h := {California.Examples.worker with head := {age := 62}, wages := (100000+extra:Nat)}
  ⟨{base := {California.Examples.owner with household := h}}, .uniform .armedForces true, 25000,true⟩

def sbp (extra : Nat) : Case :=
  let h := {California.Examples.worker with
    filing := .mfj, spouse := some {age := 59}, head := {age := 60},
    wages := (232000+extra:Nat), wagesSpouse := 82000}
  ⟨{base := {California.Examples.owner with household := h}}, .survivor true true,18000,true⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem state_cliff :
    let result := fun x => (calculate x).toOption.map
      (fun y => (y.owner.federal.line.agi,y.owner.california.worldAGI))
    result (retired 0) = some (125000,105000) ∧ result (retired 1) = some (125001,125001) ∧
    result (sbp 0) = some (250000,232000) ∧ result (sbp 1) = some (250001,250001) := by decide +kernel

end TaxLaw.Uniform
