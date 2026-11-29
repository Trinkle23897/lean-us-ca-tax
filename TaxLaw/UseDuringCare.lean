import TaxLaw.ShareAtSale
import TaxLaw.DwellingRelief
namespace TaxLaw.RealLaw
open Lean
open Realty (Occupation)
-- §218(b)(4)(C) imports the short family list, not the dependent list.
abbrev Tenant := Related.Kin
abbrev ofFamily := Related.family
def withinFamily (t : Tenant) : Prop :=
  t = .sibling ∨ t = .halfSibling ∨ t = .spouse ∨ t = .ancestor ∨ t = .descendant
theorem named_kin (t : Tenant) (b : Bool) :
    some (ofFamily t) = some b ↔ (b = true ↔ withinFamily t) := by
  cases b <;> cases t <;> unfold withinFamily <;> decide +kernel

structure Away where
  confinedNowReceiving : Bool
  wouldLiveHere : Bool
  intendsToReturn : Bool
  tenants : List Tenant
  deriving Repr,ToJson,FromJson
def admission (x : Away) : Occupation := .careFacility
  x.confinedNowReceiving x.wouldLiveHere x.intendsToReturn (!(x.tenants.all ofFamily))
def retainedDuringCare (x : Away) := Realty.occupied (admission x)
theorem continuous_occupancy (x : Away) (b : Bool) :
    some (retainedDuringCare x) = some b ↔
      (b = true ↔ x.confinedNowReceiving ∧ x.wouldLiveHere ∧ x.intendsToReturn ∧
         ∀ t ∈ x.tenants, withinFamily t) := by
  have equiv (t : Tenant) := (named_kin t (ofFamily t)).mp rfl
  simp [retainedDuringCare,admission,Realty.occupied]
  grind

def deemed : Occupation → Prop
  | .principal => True
  | .rentedOrVacantOrBuildingOrSecondHome => False
  | .careFacility r w i bar => r ∧ w ∧ i ∧ bar = false
  | .destroyed p g same again => p ∧ g ∧ same ∧ again
  | .damaged r tmp i => r ∧ tmp ∧ i
theorem stays_on_roll (x : Occupation) (b : Bool) :
    some (Realty.occupied x) = some b ↔ (b = true ↔ deemed x) := by
  cases x <;> simp [Realty.occupied,deemed] <;> grind
def admittedTenant (t : Tenant) : Away := ⟨true,true,true,[.sibling,t]⟩
theorem different_tenant :
   retainedDuringCare (admittedTenant .halfSibling) = true ∧
   retainedDuringCare (admittedTenant .collateralOrOther) = false := by decide +kernel
-- For assessments in cents on a single entire parcel. Bounds here
-- follow the existing rounded calculations for a partial exemption.
structure TaxableHome where
  owner : Bool
  veteranClaimed : Bool
  occupancy : Occupation
  effectiveClaim : Realty.FilingTime
  assessedCents : Nat
  deriving Repr,ToJson,FromJson
def homeowners (x : TaxableHome) := California.Property.exemptCents
  (Realty.homeowner x.owner x.veteranClaimed x.occupancy x.effectiveClaim) x.assessedCents
def allowance (x : TaxableHome) : Nat :=
  let full := min x.assessedCents 700000
  let partialAmount := min 560000 ((8*x.assessedCents+5)/10)
  match x.effectiveClaim with
  | .carried => full
  | .notFiled => 0
  | .filed d five due limit =>
    if d.stamp < due.stamp ∨ (d = due ∧ five) then full else if d.stamp ≤ limit.stamp then partialAmount else 0
theorem proof_of_residence (x : TaxableHome) (n : Nat) :
    some (homeowners x) = some n ↔
      ((x.owner ∧ x.veteranClaimed = false ∧ deemed x.occupancy ∧ n = allowance x) ∨
       ((x.owner = false ∨ x.veteranClaimed ∨ ¬deemed x.occupancy) ∧ n = 0)) := by
  have u := (stays_on_roll _ (Realty.occupied x.occupancy)).mp rfl
  have h : California.Property.exemptCents (Realty.filingExemption x.effectiveClaim) x.assessedCents = allowance x := by
    unfold allowance Realty.filingExemption
    cases x.effectiveClaim with
    | carried => simp [California.Property.exemptCents,Nat.min_comm]
    | notFiled => simp [California.Property.exemptCents]
    | filed d five due lim =>
      by_cases time : d.stamp < due.stamp ∨ (d = due ∧ five)
      · simp [time,California.Property.exemptCents,Nat.min_comm]
      · by_cases later : d.stamp ≤ lim.stamp <;>
          simp [time,later,California.Property.exemptCents,California.ppm]; omega
  unfold homeowners Realty.homeowner
  split
  · rw [h];grind
  · simp only [California.Property.exemptCents];grind
end TaxLaw.RealLaw
