import TaxLaw.PersonalFiling
namespace TaxLaw.PersonalLaw
open Lean
open TaxCode.Individual Taxable

-- A single qualifying biological child, age 10, the entire year.
-- Financial maintenance of the home differs from the child's
-- support or residency. Test the two statuses before using a table.
structure AfterDeath where
  calendarYearOfDeath : Nat
  jointReturnAvailableThen : Bool
  home : Kin.Cost
  wages : Nat
  /-- US citizens, full-year CA residents, one qualifying minor,
      entire year, only the widow or widower can claim the child.
      No marriage/RDP since, premiums, other items or payments. -/
  singleParentFactsVerified : Bool
  deriving Repr, FromJson, ToJson

def circumstances (s : AfterDeath) : Filer :=
  let m : Definitions.Status := ⟨false,false,false,true,true,s.home.total,s.home.paid,true⟩
  let v : Widow := ⟨.inl s.calendarYearOfDeath,false,s.jointReturnAvailableThen,s.home,true⟩
  ⟨m,some v,false,false,[⟨s.home,true,false,true,false,true,false⟩]⟩

def filing (s : AfterDeath) : Filing :=
  let r := tests (circumstances s)
  if r.surviving then .qss else if r.householdHead then .hoh else .single

theorem status_assignment (s : AfterDeath) :
    Rules.Clauses (s.home.paid ≤ s.home.total ∧ 2*s.home.paid > s.home.total)
      (s.jointReturnAvailableThen ∧ (s.calendarYearOfDeath = 2023 ∨ s.calendarYearOfDeath = 2024))
      Filing.single Filing.hoh Filing.qss (filing s) := by
  simp [Rules.Clauses,filing,tests,circumstances,survivor,Kin.qualifiesSurvivor,
    Kin.maintains,Definitions.marriedA,supportsHead]
  grind

def basedOn (s : AfterDeath) : Personal.Input :=
  let h : Household := {filing := filing s, head := {age := 40},
                          wages := s.wages, dependents := [{age := 10}]}
  {base := {California.Examples.owner with
       household := h, federalItemize := some false, californiaItemize := some false}}

structure SurvivorTax where
  status : Filing
  form3532 : Bool
  owner : Personal.Output
  deriving Repr, ToJson

def file (s : AfterDeath) : Except String SurvivorTax := do
  if !s.singleParentFactsVerified || s.calendarYearOfDeath < 2015 || s.calendarYearOfDeath ≥ 2025 ||
      s.home.paid > s.home.total || s.home.total = 0 || s.wages < 80000 || 195000 < s.wages then
    throw "Confirm prior death, custody, no remarriage, allowable household costs and wages"
  let tax ← Personal.calculate (basedOn s)
  return ⟨filing s, filing s == .hoh, tax⟩

theorem filer_both (s : AfterDeath) (x : SurvivorTax) (h : file s = .ok x) :
    x.status = (basedOn s).base.household.filing ∧ (x.form3532 = true ↔ x.status = .hoh) ∧
    Personal.calculate (basedOn s) = .ok x.owner := by
  unfold file at h
  split at h
  · simp [Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at h
  · cases a : Personal.calculate (basedOn s) <;> simp [Bind.bind,Except.bind,a] at h
    cases h
    exact ⟨rfl,by simp,rfl⟩

def family (y cost : Nat) : AfterDeath := ⟨y,true,⟨25000,cost⟩,100000,true⟩
end TaxLaw.PersonalLaw
