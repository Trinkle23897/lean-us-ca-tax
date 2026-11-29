import TaxLaw.PolicyDistribution540
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
structure StandardTable where
 statesAllowForTypeAtIssue : Nat
 newestMeetingStateCountPrescribedByNAIC : Bool
 prevailingStartOfPriorYearAtChange : Bool
 prevailingChangedBetweenStarts : Bool
 change : Date
 issue : Date
 deriving Repr,ToJson,FromJson
def useMortality (x : StandardTable) :=
 if !x.issue.valid || !x.change.valid then none else
  some ((x.newestMeetingStateCountPrescribedByNAIC && x.statesAllowForTypeAtIssue≥26) ||
    (x.prevailingStartOfPriorYearAtChange && x.prevailingChangedBetweenStarts &&
       x.change.stamp<x.issue.stamp && x.issue.year<x.change.year+3))
theorem transition_for_tables (x : StandardTable) (v : Bool) :
 useMortality x=some v ↔ x.issue.valid ∧ x.change.valid ∧
 (v=true ↔ (26≤x.statesAllowForTypeAtIssue ∧ x.newestMeetingStateCountPrescribedByNAIC) ∨
    (x.prevailingStartOfPriorYearAtChange ∧ x.prevailingChangedBetweenStarts ∧
    x.issue.stamp>x.change.stamp ∧ x.issue.year≤x.change.year+2)) := by
 unfold useMortality;grind
/-- An account statement reporting a payout already net of the
    surrender charge and loan. No termination dividend or similar
    adjustment in this illustration. -/
structure AmountsAtExit where
  actualNetPayout : Nat
  deductedLoan : Nat
  deductedSurrender : Nat
  deathProceedsIncludingAdditional : Nat
  qualifiedAdditional : Nat
  noOtherComponents : Bool
  deriving Repr,ToJson,FromJson
def components (x : AmountsAtExit) : Option (Nat × Nat × Nat) :=
 if !x.noOtherComponents || x.qualifiedAdditional>x.deathProceedsIncludingAdditional then none
 else
    let net:=x.actualNetPayout+x.deductedLoan
    some (net+x.deductedSurrender,net,x.deathProceedsIncludingAdditional-x.qualifiedAdditional)
theorem which_value (p : AmountsAtExit) (v : Nat × Nat × Nat) :
 components p=some v ↔ p.noOtherComponents ∧ v.1=v.2.1+p.deductedSurrender ∧
    v.2.1=p.actualNetPayout+p.deductedLoan ∧ v.2.2+p.qualifiedAdditional=p.deathProceedsIncludingAdditional := by
 rcases v with ⟨_,_,_⟩;unfold components;grind
end TaxLaw.DefinitionLaw
