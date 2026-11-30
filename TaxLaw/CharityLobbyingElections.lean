import TaxLaw.ContinuingPrivateStatus
namespace TaxLaw.EntityIncomeLaw
open Lean

inductive PublicClass where
  | item170b1A (clause : Nat) | support509a2 | support509a3WithoutLastSentence | other
  deriving Repr,FromJson,ToJson,DecidableEq

def electionClass : PublicClass → Bool
  | .item170b1A clause => [2,3,4,6,9].contains clause
  | .support509a2 | .support509a3WithoutLastSentence => true
  | .other => false

structure ElectoralPeriod where
   organizationClass : PublicClass
   churchOrIntegratedAuxiliarySelfOrAffiliate : Bool
   madeAsPrescribed : Option Nat
   revokedAsPrescribed : Option Nat
   begins : Nat
   ends : Nat
   deriving Repr,FromJson,ToJson

def statuteInEffect (z : ElectoralPeriod) :=
   electionClass z.organizationClass && !z.churchOrIntegratedAuxiliarySelfOrAffiliate &&
    z.madeAsPrescribed.any (·<z.ends) && !z.revokedAsPrescribed.any (·≤z.begins)

theorem effective_between (z : ElectoralPeriod) (v : Bool) :
    some (statuteInEffect z)=some v ↔
       (v ↔ electionClass z.organizationClass ∧ ¬z.churchOrIntegratedAuxiliarySelfOrAffiliate ∧
         (∃ t,z.madeAsPrescribed=some t ∧ t<z.ends) ∧
         (∀ t,z.revokedAsPrescribed=some t → z.begins<t)) := by
    cases h : z.madeAsPrescribed <;> cases k : z.revokedAsPrescribed <;>
        simp [statuteInEffect,h,k] <;> grind

def electionResult (y : TaxExempt.Years) :=
   if TaxExempt.fullTest y then some (TaxExempt.limits y) else none

theorem four_year_and_single_year (q : TaxExempt.Years) (v : TaxExempt.Limits) :
    electionResult q=some v ↔ TaxExempt.fullTest q ∧
      let a := q.current::q.preceding
      let maximum := (a.map (fun e => TaxExempt.allowanceCents e.purpose)).sum
      v.currentNontaxableCents=TaxExempt.allowanceCents q.current.purpose ∧
      v.currentExcessQuarterCents=TaxExempt.excessQuarterCents q.current ∧
      v.currentFederalExciseCents=(v.currentExcessQuarterCents+8)/16 ∧ v.stateExciseCents4911=0 ∧
      (v.fourYearExceedsTotal ↔ 200*(a.map TaxExempt.Expense.advocacy).sum>3*maximum) ∧
      (v.fourYearExceedsGrassroots ↔ 800*(a.map TaxExempt.Expense.grassroots).sum>3*maximum) ∧
      (v.denialTriggerUSCA ↔ v.fourYearExceedsTotal ∨ v.fourYearExceedsGrassroots) := by
      cases v; simp [electionResult,TaxExempt.limits,TaxExempt.exciseCents];grind

theorem allowance_by_tier (n : Nat) :
    TaxExempt.allowanceCents n =
      if n≤500000 then 20*n else if n≤1000000 then 10000000+15*(n-500000)
      else if n≤1500000 then 17500000+10*(n-1000000)
      else min 100000000 (22500000+5*(n-1500000)) := by
    unfold TaxExempt.allowanceCents;split <;> grind

structure JointAdvocacy where
   twoOrMoreInGroupByCharters : Bool
   affiliatedByVotingPower : Bool
   charterBindsOnNonCongressionalLegislation : Bool
   thisMemberDirectlyOrIndirectlyBindsOtherMembers : Bool
   boundMemberCongressCosts : Nat
   boundMemberCALegislatureCosts : Nat
   deriving Repr,ToJson,FromJson

def limitedGroup (q : JointAdvocacy) :=
    q.twoOrMoreInGroupByCharters && !q.affiliatedByVotingPower && !q.charterBindsOnNonCongressionalLegislation

/-- Amount to attribute under §4911(f)(4) only. A group outside
    paragraph (4) uses the general group rule. -/
def additionalLobbying (ca : Bool) (q : JointAdvocacy) : Option Nat :=
   if !limitedGroup q then none else if !q.thisMemberDirectlyOrIndirectlyBindsOtherMembers
   then some 0 else some (q.boundMemberCongressCosts + if ca then q.boundMemberCALegislatureCosts else 0)

theorem state_legislation_included (ca : Bool) (q : JointAdvocacy) (n : Nat) :
   additionalLobbying ca q=some n ↔ q.twoOrMoreInGroupByCharters ∧
    ¬q.affiliatedByVotingPower ∧ ¬q.charterBindsOnNonCongressionalLegislation ∧
    ((¬q.thisMemberDirectlyOrIndirectlyBindsOtherMembers ∧ n=0) ∨
      (q.thisMemberDirectlyOrIndirectlyBindsOtherMembers ∧
         n=q.boundMemberCongressCosts+(if ca then q.boundMemberCALegislatureCosts else 0))) := by
    simp [additionalLobbying,limitedGroup];grind
end TaxLaw.EntityIncomeLaw
