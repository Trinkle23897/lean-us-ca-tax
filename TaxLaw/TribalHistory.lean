import TaxLaw.TribalEmployment
namespace TaxLaw.Tribal
open Lean
/-- Original issue for a refunding. An earlier uncorrected failure
    remains a bar in later years. A current-year failure affects
    interest after that December 31. Need all earlier tests. -/
def completePeriods (original : Date) (period : Nat) (xs : List TestingYear) :=
  (xs.map TestingYear.year) == ((List.range (period-first original)).map (first original + ·))

def passed : EndResult → Option Bool
  | .meets | .cured => some true
  | .ceasesAfterDecember31 => some false
  | _ => none

def continuing (original : Date) (period : Nat) (xs : List TestingYear) :=
  if original.valid && original.year ≤ period && completePeriods original period xs then
    Lists.combine true (xs.map (fun y => passed (employment original y))) else none

theorem after_failure (d : Date) (t : Nat) (xs : List TestingYear)
    (ok : d.valid) (past : d.year ≤ t) (dates : completePeriods d t xs) :
    continuing d t xs = some false ↔ ∃ y ∈ xs, employment d y = .ceasesAfterDecember31 := by
  have failed (r : EndResult) : passed r = some false ↔ r = .ceasesAfterDecember31 := by
    cases r <;> decide
  simp [continuing,ok,past,dates,Lists.combine,failed]

theorem all_prior_years (d : Date) (t : Nat) (xs : List TestingYear) (y : Nat)
    (ok : continuing d t xs = some true) :
    (∃ x ∈ xs, x.year = y) ↔ first d ≤ y ∧ y < t := by
  unfold continuing at ok; split at ok <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true,completePeriods,beq_iff_eq] at h
  have l := congrArg (fun years : List Nat => y ∈ years) h.2
  simp only [List.mem_map,List.mem_range] at l
  rw [l]
  constructor
  · rintro ⟨n,m,eq⟩; omega
  · intro z; exact ⟨y-first d,by omega,by omega⟩

theorem every_year_counted (d : Date) (t : Nat) (xs : List TestingYear)
    (openTax : continuing d t xs = some true) (y : TestingYear) (one : y ∈ xs) :
    employment d y = .meets ∨ employment d y = .cured := by
  unfold continuing at openTax; split at openTax <;> try contradiction
  have e := List.mem_map_of_mem (f := fun a => passed (employment d a)) one
  have r : passed (employment d y) = some true := (all_checks _).1 openTax _ e
  cases h : employment d y <;> simp_all [passed]

def employmentCase (n : Nat) : TestingYear :=
  let pay := [Wages.mk 1 2023 true .enrolled 80000,⟨2,2023,true,.spouseOfEnrolled,20000⟩,
              ⟨3,2024,true,.enrolled,90000⟩,⟨4,2023,false,.enrolled,40000⟩]
  ⟨2024,pay,2300000,some ⟨⟨2025,3,31⟩,n⟩,true⟩

theorem first_failure :
    continuing ⟨2021,1,1⟩ 2024 [] = some true ∧
    continuing ⟨2021,1,1⟩ 2025 [] = none ∧
    continuing ⟨2021,1,1⟩ 2025 [employmentCase 2000000] = some true ∧
    continuing ⟨2021,1,1⟩ 2025 [employmentCase 2000001] = some false := by decide +kernel
end TaxLaw.Tribal
