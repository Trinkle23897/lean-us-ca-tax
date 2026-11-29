import TaxLaw.RegularTaxUnder26
import TaxLaw.OptionTranche
namespace TaxLaw.MinimumLaw
open Lean
open ISO (Grant Exercise)
open California (Date)

/-- Section 422(d) applies to the shares first exercisable in a calendar
    year even if the employee exercises only a subset that year. -/
def splitGrant (x : Exercise) : Option (Nat × Nat) :=
  let g := x.grant
  if [g.adopted,g.shareholdersApproved,g.granted,g.firstExercisable,g.expiry].all Date.valid &&
       g.granted.stamp ≤ g.firstExercisable.stamp && g.firstExercisable.stamp ≤ g.expiry.stamp && ISO.plan g then
    let n := EmployeeStock.incentiveShares x
    some (n,x.firstExercisableShares-n)
  else none

def EligiblePlan (g : Grant) :=
  [g.adopted,g.shareholdersApproved,g.granted,g.firstExercisable,g.expiry].all Date.valid ∧
  g.granted.stamp ≤ g.firstExercisable.stamp ∧ g.firstExercisable.stamp ≤ g.expiry.stamp ∧
  g.employmentPurpose ∧ g.issuerAndStockInEmployerGroup ∧ g.planSharesAndEmployeesSpecified ∧
  g.lifetimeExerciseByEmployeeOnly ∧ g.transferableOnlyAtDeath ∧ ¬g.optedOut ∧ ¬g.election83i ∧
  (ISO.within g.adopted 12 g.shareholdersApproved ∨ ISO.within g.shareholdersApproved 12 g.adopted) ∧
  ISO.within (if g.adopted.stamp ≤ g.shareholdersApproved.stamp then g.adopted
              else g.shareholdersApproved) 120 g.granted ∧ g.adopted.stamp ≤ g.granted.stamp ∧
  (if g.votingPowerOverTenPercentAfterAttribution then
    10*g.strike ≥ 11*g.grantFMV ∧ ISO.within g.granted 60 g.expiry
   else
    (g.strike ≥ g.grantFMV ∨ g.goodFaithValuationError) ∧ ISO.within g.granted 120 g.expiry)

def MaxShares (g : Grant) (total : Nat) (v : Nat × Nat) :=
  v.1 + v.2 = total ∧ v.1*g.grantFMV ≤ 100000-g.priorFirstExercisableValue ∧
  (v.2 = 0 ∨ 100000-g.priorFirstExercisableValue < (v.1+1)*g.grantFMV)

theorem last_covered_share (g : Grant) (total : Nat) (v : Nat × Nat) :
    let k := ISO.sharesWithinLimit g.priorFirstExercisableValue g.grantFMV total
    (k,total-k) = v ↔ MaxShares g total v := by
  obtain ⟨n,m⟩ := v
  simp only [ISO.sharesWithinLimit,ISO.room,MaxShares,Prod.mk.injEq]
  by_cases z : g.grantFMV = 0
  · simp [z]; omega
  have pos := Nat.pos_of_ne_zero z
  rw [ite_eq_right z, ←Nat.le_div_iff_mul_le pos, ←Nat.div_lt_iff_lt_mul pos]
  omega

theorem limits_after_attribution (x : Exercise) (v : Nat × Nat) :
    splitGrant x = some v ↔ EligiblePlan x.grant ∧ MaxShares x.grant x.firstExercisableShares v := by
  have share := last_covered_share x.grant x.firstExercisableShares v
  simp only at share
  rw [←share]
  clear share
  by_cases hp : x.grant.votingPowerOverTenPercentAfterAttribution <;>
    simp [splitGrant, EmployeeStock.incentiveShares, EligiblePlan, ISO.plan, ISO.priceTerm, hp,
          and_assoc]

/-- A representative whole-dollar tranche. Other options granted earlier
    and first exercisable this year use up the limit first. -/
def trancheFirst (other : Nat) : Exercise :=
  { Cases.highISO with grant := {Cases.highISO.grant with priorFirstExercisableValue := other} }
end TaxLaw.MinimumLaw
