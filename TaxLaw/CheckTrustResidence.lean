import TaxLaw.BusinessDays
import TaxLaw.StatutoryCheck

namespace TaxLaw.CheckTrustResidence
open Lean California

structure Residence where
  establishedAtReceipt : Bool
  residentDuringAccumulation : Bool
  departure : Option Date
  returnToCalifornia : Option Date
  presumptionRebutted : Bool
  deriving Repr, ToJson, FromJson

structure Period where
  receipt : Date
  observedThrough : Date
  accumulated : Bool
  facts : Residence
  deriving Repr, ToJson, FromJson

def start (p : Period) := civilDay {p.receipt with year := 2024}
def stop (p : Period) := civilDay {p.receipt with year := 2026}
def first (p : Period) := civilDay p.receipt

/-- Record a departure before distribution and the first return after it.
    The two anniversaries of every valid date in 2025 are valid. -/
def valid (p : Period) :=
  p.receipt.valid2025 && p.observedThrough.valid && first p ≤ civilDay p.observedThrough &&
    p.facts.departure.all (fun d => d.valid && civilDay d < first p) &&
    p.facts.returnToCalifornia.all (fun d => p.facts.departure.isSome &&
      d.valid && first p < civilDay d && civilDay d ≤ civilDay p.observedThrough)

def left (p : Period) :=
  p.accumulated && p.facts.residentDuringAccumulation && !p.facts.presumptionRebutted &&
  p.facts.departure.any (fun d => start p ≤ civilDay d && civilDay d < first p)

def Presumable (p : Period) : Prop :=
  p.facts.residentDuringAccumulation ∧ p.accumulated ∧ ¬p.facts.presumptionRebutted ∧
  ∃ day, p.facts.departure = some day ∧ start p ≤ civilDay day ∧ civilDay day < first p

theorem left_during_year (p : Period) : left p ↔ Presumable p := by
  cases h : p.facts.departure <;> simp [left,Presumable,h] <;> grind

def CaliforniaAt (p : Period) : Prop :=
  p.facts.establishedAtReceipt ∨ (Presumable p ∧ ∃ day, p.facts.returnToCalifornia = some day ∧
    first p < civilDay day ∧ civilDay day ≤ stop p)

def StillOpen (p : Period) : Prop :=
  ¬p.facts.establishedAtReceipt ∧ Presumable p ∧ p.facts.returnToCalifornia = none ∧
    civilDay p.observedThrough < stop p

def status (p : Period) : Option Bool :=
  if p.facts.establishedAtReceipt then some true
  else if !left p then some false
  else match p.facts.returnToCalifornia with
    | some d => some (first p < civilDay d && civilDay d ≤ stop p)
    | none => if stop p ≤ civilDay p.observedThrough then some false else none

theorem residency (p : Period) :
    (status p = some true ↔ CaliforniaAt p) ∧ (status p = none ↔ StillOpen p) := by
  cases h : p.facts.returnToCalifornia <;>
    simp [status,CaliforniaAt,StillOpen,h,← left_during_year] <;> grind

def Status (p : Period) (resident : Bool) : Prop :=
  ¬ StillOpen p ∧ (resident ↔ CaliforniaAt p)

theorem determined (p : Period) (resident : Bool) : status p = some resident ↔ Status p resident := by
  simp only [Status,← (residency p).1,← (residency p).2]
  cases status p with
  | none => simp
  | some b => cases b <;> cases resident <;> simp

def moving (back : Option Date) (asOf : Date) : Period :=
  ⟨⟨2025,2,28⟩,asOf,true,⟨false,true,some ⟨2024,2,28⟩,back,false⟩⟩

theorem residence_boundary :
    status (moving (some ⟨2026,2,28⟩) ⟨2026,3,1⟩) = some true ∧
    status (moving (some ⟨2026,3,1⟩) ⟨2026,3,1⟩) = some false ∧
    status (moving none ⟨2026,2,27⟩) = none := by decide +kernel

end TaxLaw.CheckTrustResidence
