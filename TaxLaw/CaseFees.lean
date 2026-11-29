import TaxLaw.SeparateDeductions
namespace TaxLaw.OrdinaryBase
open Lean
open Definitions Lists
def prohibited : Discrimination → Nat
  | .civil302 => 62
  | .congressional201to208 => 63
  | .laborRelations => 64
  | .fairLabor => 65
  | .age4or15 => 66
  | .rehabilitation501or504 => 67
  | .erisa510 => 68
  | .titleIX => 69
  | .polygraph => 70
  | .adjustmentRetraining => 71
  | .familyLeave105 => 72
  | .veteransCh43 => 73
  | .revised1977or1979or1980 => 74
  | .civil703or704or717 => 75
  | .housing804to806or808or818 => 76
  | .disability102or202or302or503 => 77
  | .federalWhistleblowerProtection => 78
  | .anyCivilRightsOrEmploymentLawIncludingCommonLaw => 79
def grounds := codes 62 18
def unlawful : Action → Nat
  | .discrimination b => prohibited b
  | _ => 0

theorem discrimination_claims (kind : Action) :
    Lists.read (.logic .anyOf) grounds (matchedFacts grounds (· == unlawful kind)) =
       .resolved (.test (.condition (unlawful kind != 0))) := by
  rw [all_tests _ _ _ (by decide)]
  cases kind <;> try decide +kernel
  rename_i b
  cases b <;> decide +kernel

def otherClaim (provisionOfLawOrPermittedCommonLaw civilRights employment : Bool) :=
  if provisionOfLawOrPermittedCommonLaw && (civilRights || employment) then
    Action.discrimination .anyCivilRightsOrEmploymentLawIncludingCommonLaw
  else .other

def after2017 : Action → Bool
  | .exchange21F | .stateFalseClaims | .commodities23 => true
  | _ => false
-- Only the expansion of the whistleblower category, not a backcast
-- of all amounts and §62(a)(20) conditions.
def withinExpansion (year : Nat) (p : Proceeding) :=
  if year ≤ 2017 && after2017 p.kind then 0 else fees false p
theorem underlying_law (p q r : Bool) (a : Proceeding) :
    (unlawful (otherClaim p q r) ≠ 0 ↔ p ∧ (q ∨ r)) ∧
    withinExpansion 2025 a = fees false a ∧
    (after2017 a.kind → withinExpansion 2017 a = 0 ∧ fees true a = 0) := by
  cases h : a.kind <;> simp [otherClaim,withinExpansion,fees,after2017,category21,h] <;>
    grind [unlawful,prohibited]

theorem no_whistleblower_conflation (n m : Nat) :
    let retaliation : Proceeding := ⟨.discrimination .federalWhistleblowerProtection,n,m⟩
    let tipAward : Proceeding := ⟨.irs7623b,n,m⟩
    fees false retaliation = fees false tipAward ∧
      fees true retaliation = min n m ∧ fees true tipAward = 0 := ⟨rfl,rfl,rfl⟩
end TaxLaw.OrdinaryBase
