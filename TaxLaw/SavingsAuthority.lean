import TaxLaw.AbleProgram
namespace TaxLaw.ExclusionLaw
open Lean
-- California's corporate provisions import the §72 inclusion.
-- Return only income here. The personal rate belongs to Part 10.
def convertedFiling (x : Pension.School × Nat) := (converted true x).map Converted.ordinaryEarnings
theorem contribution_not_included (x : Pension.School × Nat) (v : Nat) :
 convertedFiling x=some v ↔ x.1.amount>0 ∧ EligibleRollover false x x.1.amount ∧ v=x.1.earnings := by
 simp [convertedFiling,converted,anniversary_and_age];grind

inductive AbleRule
 | oneAccount | opening | expenses | disabilityDetermination | abuse | transferTaxes | betweenAccounts
 | otherwiseNecessaryOrAppropriate
 deriving Repr, DecidableEq, ToJson, FromJson
-- §529A(g) includes consultation for disability determinations.
-- §529(g) covers necessary or appropriate anti-abuse and
-- implementing regulations, including chapters 11 through 13.
def guidance529A (k : AbleRule) := (Mandate.prescribe,k == .disabilityDetermination)
theorem guidance_and_consultation (k : AbleRule) (v : Mandate × Bool) :
 some (guidance529A k)=some v ↔ v.1=.prescribe ∧ (v.2=true ↔ k=.disabilityDetermination) := by
 cases v;simp [guidance529A];grind
def guidance529 (necessaryOrAppropriateIncludingTransferTaxes : Bool) :=
 rule125 necessaryOrAppropriateIncludingTransferTaxes
theorem anti_abuse (n : Bool) (v : Mandate) :
 guidance529 n=some v ↔ n ∧ v=.prescribe := necessary_rules n v
end TaxLaw.ExclusionLaw
