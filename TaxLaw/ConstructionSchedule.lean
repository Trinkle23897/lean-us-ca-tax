import TaxLaw.RebatesDue
namespace TaxLaw.BondLaw
open Lean
structure Construction where
 price : Nat
 heldReserveAndIssuanceCosts : Nat
 earningsNetOfGovernmentObligationsAndReserve : Nat
 timelyReserveAndReplacementEarningsIncludingEarningsOnEarnings : Nat
 timelyElectionLeavingReserveOut : Bool
 qualifyingWork : Nat
 allBondsPublicCharityOrQualifyingOwnership : Bool
 refundingPortion : Bool
 deriving Repr,FromJson,ToJson
-- Exclude all earnings beyond the earlier of substantial
-- completion and two years for the reserve field. Use the
-- applicable estimate/actual valuation for each testing date.
def availableFunds (x : Construction) :=
 x.price-x.heldReserveAndIssuanceCosts+x.earningsNetOfGovernmentObligationsAndReserve+
 (if x.timelyElectionLeavingReserveOut then 0 else x.timelyReserveAndReplacementEarningsIncludingEarningsOnEarnings)
def eligibleConstruction (x : Construction) :=
 let v:=availableFunds x
 (v,!x.refundingPortion && x.allBondsPublicCharityOrQualifyingOwnership && Issue.percentAtLeast 75 x.qualifyingWork v)
theorem reconstruction_included (x : Construction) (v : Nat × Bool) :
 some (eligibleConstruction x)=some v ↔
 v.1=availableFunds x ∧ (v.2 ↔ v.1>0 ∧ 3*v.1≤4*x.qualifyingWork ∧ x.qualifyingWork≤v.1 ∧
   x.allBondsPublicCharityOrQualifyingOwnership ∧ ¬x.refundingPortion) := by
 rcases v with ⟨a,b⟩;simp [eligibleConstruction,Issue.percentAtLeast,ExclusionLaw.sameAnswer b];grind
structure SpendingDate where
 available : Nat
 governmentalExpenditureExcludingPrincipal : Nat
 deriving Repr,FromJson,ToJson
def shortfall (pct : Nat) (q : SpendingDate) :=
 pct*q.available-100*q.governmentalExpenditureExcludingPrincipal
structure Milestones where
 eligibleIssue : Bool
 six : SpendingDate
 twelve : SpendingDate
 eighteen : SpendingDate
 twentyFour : SpendingDate
 onlyReasonableRetainage : Bool
 thirtySix? : Option SpendingDate
 deriving Repr,FromJson,ToJson
def stages (x : Milestones) :=
 x.eligibleIssue && shortfall 10 x.six==0 && shortfall 45 x.twelve==0 && shortfall 75 x.eighteen==0
def constructionRelief (x : Milestones) :=
 if !stages x then some false
 else if shortfall 100 x.twentyFour=0 then some true
 else if x.onlyReasonableRetainage && shortfall 95 x.twentyFour==0
 then x.thirtySix?.map (fun k=>shortfall 100 k==0) else some false
def mayWait (x : Milestones) := x.onlyReasonableRetainage && shortfall 95 x.twentyFour==0
theorem no_early_confirmation (x : Milestones) (v : Bool) :
 constructionRelief x=some v ↔
 (stages x → shortfall 100 x.twentyFour>0 → mayWait x → x.thirtySix?.isSome) ∧
 (v ↔ stages x ∧ (shortfall 100 x.twentyFour=0 ∨
  (mayWait x ∧ ∃ final,x.thirtySix?=some final ∧ shortfall 100 final=0))) := by
 cases h:x.thirtySix? <;> simp [constructionRelief,h,mayWait] <;>grind
structure SplitBuild where
 issueIndex : Nat
 lastDayOfFirstYear : Nat
 loanIndex : Nat
 electedResetByIssueDay : Bool
 loansToAtLeastTwoPersons : Bool
 allConstructionInOnePortionElectedByIssuance : Bool
 refundPortion : Bool
 deriving Repr,FromJson,ToJson
def separatePortion (x : SplitBuild) :=
 let startsOn:=if !x.refundPortion && x.electedResetByIssueDay && x.loansToAtLeastTwoPersons
      then min x.loanIndex (x.lastDayOfFirstYear+1) else x.issueIndex
 (x.refundPortion||x.allConstructionInOnePortionElectedByIssuance,startsOn,decide (startsOn>x.issueIndex))
theorem earlier_earnings_exposed (x : SplitBuild) (v : Bool × Nat × Bool) :
 some (separatePortion x)=some v ↔
 (v.1 ↔ x.allConstructionInOnePortionElectedByIssuance ∨ x.refundPortion) ∧
 (if x.refundPortion ∨ ¬x.electedResetByIssueDay ∨ ¬x.loansToAtLeastTwoPersons then v.2.1=x.issueIndex
  else if x.loanIndex≤x.lastDayOfFirstYear then v.2.1=x.loanIndex else v.2.1=x.lastDayOfFirstYear+1) ∧
 (v.2.2 ↔ v.2.1>x.issueIndex) := by
 rcases v with ⟨a,b,c⟩;simp [separatePortion,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer c];grind
def finishProject (year3 : Option Nat) : Milestones :=
 ⟨true,⟨100,10⟩,⟨100,45⟩,⟨100,75⟩,⟨100,95⟩,true,year3.map (⟨100,·⟩)⟩
end TaxLaw.BondLaw
