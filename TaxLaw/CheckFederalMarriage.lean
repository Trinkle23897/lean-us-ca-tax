import TaxLaw.StatutoryCheck
import TaxLaw.Kin
import TaxLaw.BusinessDays

namespace TaxLaw.CheckFederalMarriage
open Lean StatutoryCheck

open California (Date)

inductive UnionRecord where
  | marriage | finalDivorce | separateMaintenance | noMarriage
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Relation where
  | byBirth | step | adopted | lawfulPlacementForAdoption | fosterByAgency | fosterByCourt | other
  deriving DecidableEq, Repr, ToJson, FromJson

/-- The exemption amount is zero in 2025. §151(d)(5)(B) preserves
    entitlement. A §152(e) release alone does not defeat §7703(b). -/
inductive Dependency where
  | qualifyingChild | qualifyingRelative | onlyDisqualifiedBy152e | neither
  deriving DecidableEq, Repr, ToJson, FromJson

structure Child where
  relation : Relation
  dependentClass : Dependency
  sharedPrincipalHomeDays : Nat
  birthOrPlacementInYear : Option Date := none
  deathInYear : Option Date := none
  deriving Repr, ToJson, FromJson

def Child.days (c : Child) (first last : Date) :=
  civilDay (c.deathInYear.getD last) - civilDay (c.birthOrPlacementInYear.getD first) + 1

def Child.valid (c : Child) (first last : Date) :=
  let a := c.birthOrPlacementInYear.getD first
  let b := c.deathInYear.getD last
  a.valid && b.valid && first.stamp ≤ a.stamp && a.stamp ≤ b.stamp &&
    b.stamp ≤ last.stamp && c.sharedPrincipalHomeDays ≤ c.days first last

def Child.admitted (first last : Date) (c : Child) :=
  c.relation != .other && c.dependentClass != .neither && 2*c.sharedPrincipalHomeDays > c.days first last

def Child.entitled (first last : Date) (c : Child) : Prop :=
  (c.relation = .byBirth ∨ c.relation = .step ∨ c.relation = .adopted ∨
    c.relation = .lawfulPlacementForAdoption ∨ c.relation = .fosterByAgency ∨ c.relation = .fosterByCourt) ∧
  (c.dependentClass = .qualifyingChild ∨ c.dependentClass = .qualifyingRelative ∨
    c.dependentClass = .onlyDisqualifiedBy152e) ∧
  c.sharedPrincipalHomeDays > c.days first last - c.sharedPrincipalHomeDays

theorem child_exact (first last : Date) (c : Child) : Child.admitted first last c = true ↔ Child.entitled first last c := by
  have k : 2*c.sharedPrincipalHomeDays > c.days first last ↔
      c.sharedPrincipalHomeDays > c.days first last - c.sharedPrincipalHomeDays := by omega
  rcases c with ⟨r,d,n,b,z⟩
  cases r <;> cases d <;> simp_all [Child.admitted, Child.entitled]

/-- One tested spouse relationship. The survivor's new marriage, if
    any, has its own status. Count legally deemed household presence. -/
structure Household where
  firstDay : Date
  lastDay : Date
  spouseDeath : Option Date
  unionAtMeasurement : UnionRecord
  separateReturn : Bool
  maintainedAsTaxpayerHome : Bool
  costsPaidByTaxpayerCents : Nat
  costsPaidByOthersCents : Nat
  spouseMemberDaysInLastSixMonths : Nat
  children : List Child
  deriving Repr, ToJson, FromJson

def day (x : Household) : Date :=
  match x.spouseDeath with
  | some d => if x.firstDay.stamp ≤ d.stamp ∧ d.stamp ≤ x.lastDay.stamp then d else x.lastDay
  | none => x.lastDay

def datesOK (x : Household) :=
  x.firstDay.valid2025 && x.lastDay.valid && x.firstDay.stamp ≤ x.lastDay.stamp &&
    civilDay x.lastDay - civilDay x.firstDay < 371 && x.spouseDeath.all (fun d =>
      d.valid && (x.firstDay.stamp ≤ d.stamp || x.unionAtMeasurement != .marriage)) &&
    x.spouseMemberDaysInLastSixMonths ≤ min 184 (civilDay x.lastDay - civilDay x.firstDay + 1) &&
    x.children.all (fun c => c.valid x.firstDay x.lastDay)

def livedApart (x : Household) :=
  x.separateReturn && x.maintainedAsTaxpayerHome &&
    Kin.maintains ⟨x.costsPaidByTaxpayerCents+x.costsPaidByOthersCents, x.costsPaidByTaxpayerCents⟩ &&
    x.spouseMemberDaysInLastSixMonths == 0 && x.children.any (Child.admitted x.firstDay x.lastDay)

def conditionsB (x : Household) : Prop :=
  x.separateReturn = true ∧ x.maintainedAsTaxpayerHome = true ∧
  (∃ c ∈ x.children, Child.entitled x.firstDay x.lastDay c) ∧ x.costsPaidByTaxpayerCents > x.costsPaidByOthersCents ∧
    x.spouseMemberDaysInLastSixMonths = 0

theorem apart_exact (x : Household) : livedApart x = true ↔ conditionsB x := by
  have h : Kin.maintains ⟨x.costsPaidByTaxpayerCents+x.costsPaidByOthersCents,x.costsPaidByTaxpayerCents⟩ =
      true ↔ x.costsPaidByTaxpayerCents > x.costsPaidByOthersCents := by simp [Kin.maintains]; omega
  simp only [livedApart, conditionsB, Bool.and_eq_true, List.any_eq_true, child_exact, h, beq_iff_eq]
  grind

structure Status where
  measured : Date
  marriedUnderA : Bool
  marriedWhenBInvoked : Bool
  deriving DecidableEq, Repr, ToJson

def missing := "Verify the taxable year beginning in 2025, death record and residence-day counts"

def run (x : Household) : Outcome Status :=
  let married := x.unionAtMeasurement == .marriage
  if !datesOK x then .needs missing
  else if married && livedApart x then .special ⟨day x,true,false⟩
  else .ordinary ⟨day x,married,married⟩

def law (x : Household) (y : Outcome Status) : Prop :=
  (datesOK x = false ∧ y = .needs missing) ∨
  (datesOK x = true ∧ ∃ d,
    (x.spouseDeath = some d ∧ x.firstDay.stamp ≤ d.stamp ∧ d.stamp ≤ x.lastDay.stamp ∨
     (¬∃ a, x.spouseDeath = some a ∧ x.firstDay.stamp ≤ a.stamp ∧ a.stamp ≤ x.lastDay.stamp) ∧ d = x.lastDay) ∧
    ((x.unionAtMeasurement ≠ .marriage ∧ y = .ordinary ⟨d,false,false⟩) ∨
     (x.unionAtMeasurement = .marriage ∧ ¬conditionsB x ∧ y = .ordinary ⟨d,true,true⟩) ∨
     (x.unionAtMeasurement = .marriage ∧ conditionsB x ∧ y = .special ⟨d,true,false⟩)))

theorem agrees (x : Household) (y : Outcome Status) : run x = y ↔ law x y := by
  have time (d : Date) : (x.spouseDeath = some d ∧ x.firstDay.stamp ≤ d.stamp ∧ d.stamp ≤ x.lastDay.stamp ∨
      (¬∃ a, x.spouseDeath = some a ∧ x.firstDay.stamp ≤ a.stamp ∧ a.stamp ≤ x.lastDay.stamp) ∧
      d = x.lastDay) ↔ d = day x := by
    cases z : x.spouseDeath <;> simp [day, z] <;> grind
  simp only [run, law, time, ← apart_exact, Bool.and_eq_true, beq_iff_eq]
  clear time
  by_cases h : x.unionAtMeasurement = .marriage <;> cases hd : datesOK x <;>
    cases ha : livedApart x <;> simp [h, eq_comm] <;> grind

def released : Household := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,none,.marriage,true,true,10001,10000,0,
  [⟨.byBirth,.onlyDisqualifiedBy152e,183,none,none⟩]⟩

theorem custody_release_and_exact_half :
    run released = .special ⟨⟨2025,12,31⟩,true,false⟩ ∧
    run {released with costsPaidByTaxpayerCents := 10000} = .ordinary ⟨⟨2025,12,31⟩,true,true⟩ ∧
    run {released with spouseDeath := some ⟨2025,7,5⟩, spouseMemberDaysInLastSixMonths := 5} =
      .ordinary ⟨⟨2025,7,5⟩,true,true⟩ := by decide +kernel

def marriage : Rule := rule law run agrees released

end TaxLaw.CheckFederalMarriage
