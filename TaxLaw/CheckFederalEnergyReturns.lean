import TaxLaw.StatutoryCheck
import TaxLaw.CheckFederalRetrofit

namespace TaxLaw.CheckFederalEnergyReturns
open Lean StatutoryCheck

open California (Date)
open CheckFederalEnergyProofs CheckFederalRetrofit

inductive ProductRole where
  | insulationOrAudit | enabling | separateIndoorUnit | specified
  deriving Repr,ToJson,FromJson,DecidableEq

structure ProducerCase where
  manufacturer : Manufacturer
  role : ProductRole
  produced : Date
  entersCommerce : Date
  placedInService : Date
  requestedCode : Option Date
  deriving Repr,ToJson,FromJson

inductive Case where | homeowner (x : Claim) | manufacturer (m : ProducerCase)
  deriving Repr,ToJson,FromJson

inductive Decision where
  | credit (value : Balance)
  | manufacturerUnqualified
  | obligations (provideCodeBy : Option Date) (reportViaEnergyCreditsOnlineBy : Option Date)
  deriving Repr,DecidableEq,ToJson

def latest (a b : Date) := if a.stamp ≤ b.stamp then b else a

theorem actual_deadline (a b c : Date) :
    let d := latest (latest a b) c
    d ∈ [a,b,c] ∧ d.stamp = max (max a.stamp b.stamp) c.stamp := by
  unfold latest
  grind

def exempt (m : ProducerCase) :=
  (m.placedInService.year != 2025 && (m.entersCommerce.year != 2025 || m.role == .enabling)) ||
    m.role == .insulationOrAudit || m.role == .separateIndoorUnit

def dates (m : ProducerCase) :=
  m.produced.valid && m.placedInService.valid && m.entersCommerce.valid &&
    m.produced.stamp ≤ m.entersCommerce.stamp && m.entersCommerce.stamp ≤ m.placedInService.stamp &&
    m.requestedCode.all Date.valid && m.manufacturer.application.valid &&
    m.manufacturer.irsValidated.all (fun d => d.valid && m.manufacturer.application.stamp ≤ d.stamp)

def deadline (m : ProducerCase) :=
  latest (latest m.placedInService (m.requestedCode.getD m.placedInService))
    (m.manufacturer.irsValidated.getD m.produced)

def producer (m : ProducerCase) : Outcome Decision :=
  if exempt m then .outside
  else if !dates m then .needs need
  else if !registered m.manufacturer m.produced then .ordinary .manufacturerUnqualified
  else
    let report := if m.role == .enabling || m.entersCommerce.year != 2025 then none
      else some (⟨2026,1,15⟩ : Date)
    let label := if m.placedInService.year == 2025 then some (deadline m) else none
    .special (.obligations label report)

def obligations (m : ProducerCase) (y : Outcome Decision) : Prop :=
  (exempt m ∧ y = .outside) ∨ (¬exempt m ∧
    ((¬dates m ∧ y = .needs need) ∨ (dates m ∧
      ((¬effective m.manufacturer m.produced ∧ y = .ordinary .manufacturerUnqualified) ∨
       (effective m.manufacturer m.produced ∧ y = .special (.obligations
          (if m.placedInService.year = 2025 then some (deadline m) else none)
          (if m.entersCommerce.year = 2025 ∧ m.role ≠ .enabling then some ⟨2026,1,15⟩ else none)))))))

theorem producer_exact (m : ProducerCase) (y : Outcome Decision) :
    producer m = y ↔ obligations m y := by
  have ok : dates m → (registered m.manufacturer m.produced = true ↔ effective m.manufacturer m.produced) := by
    intro h
    exact registration_exact _ _ (by simp only [dates,Bool.and_eq_true] at h; grind)
  simp only [producer,obligations,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  grind

def homeowner : Outcome Balance → Outcome Decision
  | .outside => .outside
  | .needs m => .needs m
  | .ordinary a => .ordinary (.credit a)
  | .special a => .special (.credit a)

def run : Case → Outcome Decision
  | .homeowner x => homeowner (CheckFederalRetrofit.run x)
  | .manufacturer m => producer m

def law (x : Case) (y : Outcome Decision) : Prop :=
  match x with
  | .homeowner s => ∃ b, CheckFederalRetrofit.law s b ∧ y = homeowner b
  | .manufacturer m => obligations m y

theorem agrees (x : Case) (y : Outcome Decision) : run x = y ↔ law x y := by
  cases x with
  | homeowner _ => simp [run,law,←CheckFederalRetrofit.agrees,eq_comm]
  | manufacturer m => exact producer_exact m y

def schedule (e : ProductRole) : Case := .manufacturer
  ⟨exampleID.producer,e,⟨2025,3,31⟩,⟨2025,4,4⟩,⟨2025,4,27⟩,some ⟨2025,5,1⟩⟩

theorem reporting_exception :
    run (schedule .specified) = .special (.obligations (some ⟨2025,5,22⟩) (some ⟨2026,1,15⟩)) ∧
    run (schedule .enabling) = .special (.obligations (some ⟨2025,5,22⟩) none) ∧
    run (schedule .separateIndoorUnit) = .outside := by decide +kernel

def efficiency : Rule := rule law run agrees (.homeowner build)

end TaxLaw.CheckFederalEnergyReturns
