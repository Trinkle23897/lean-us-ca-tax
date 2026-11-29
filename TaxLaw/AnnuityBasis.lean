import TaxLaw.EquityRevenue
import TaxLaw.RetirementIncome
namespace TaxLaw.ReceiptsLaw
open Lean
open Pension
-- The additional unrecovered state basis is under §§17507,17504,
-- 17506,17501,17551. Inputs are taxable federally and balance.
def basisAfter (p : Nat × Nat) : Nat × Nat :=
 let q := recover p.1 p.2
 (p.1-q.used,q.balance)
theorem not_twice (p : Nat × Nat) (v : Nat × Nat) :
 some (basisAfter p) = some v ↔
 v.1+p.2=v.2+p.1 ∧ (v.1=0 ∨ v.2=0) := by
 cases v; simp [basisAfter,recover];omega

structure AnnuityElection where
 starting : California.Date
 repealElected : Bool
 federalTransactionsAndYears99514 : Bool
 deriving Repr,ToJson,FromJson
-- Other transition rules follow PL 99-514. §844 of PL 109-280
-- does not amend §72(e) for California.
def amendments72 (x : AnnuityElection) : Option (Bool × Bool × Bool) :=
 let n := x.starting.stamp
 if x.starting.valid then some (x.federalTransactionsAndYears99514,
    n>19861231 || (x.repealElected && n>19860701), false) else none
theorem old_employee_rule (x : AnnuityElection) (v : Bool × Bool × Bool) :
 amendments72 x = some v ↔
 x.starting.valid ∧ v.1=x.federalTransactionsAndYears99514 ∧ ¬v.2.2 ∧
 (v.2.1 = true ↔ x.starting.stamp>19861231 ∨
    x.repealElected ∧ 19860701<x.starting.stamp ∧ x.starting.stamp≤19861231) := by
 rcases v with ⟨a,b,c⟩;simp [amendments72];grind
-- Split mixed employer contributions. Determine each portion's
-- inclusion under §72(c)(1)(A) or (e)(6).
structure EarlierPremium where
 contributedIn : Nat
 includibleThen : Bool
 wouldBeExemptIfDirect : Bool
 by911 : Bool
 pre1963CreditsUnderApplicableMarch1962Plan : Bool
 foreignMissionaryCredits : Bool
 deriving Repr,ToJson,FromJson
def employerCost (ca : Bool) (p : EarlierPremium) :=
 p.includibleThen || (p.wouldBeExemptIfDirect &&
 (ca || p.contributedIn≤1962 || !p.by911 ||
 p.pre1963CreditsUnderApplicableMarch1962Plan || p.foreignMissionaryCredits))
theorem exception_removed (ca : Bool) (p : EarlierPremium) (v : Bool) :
 some (employerCost ca p) = some v ↔
 (v=false ↔ ¬p.includibleThen ∧ (¬p.wouldBeExemptIfDirect ∨
     (¬ca ∧ p.contributedIn>1962 ∧ p.by911 ∧ ¬p.foreignMissionaryCredits ∧
       ¬p.pre1963CreditsUnderApplicableMarch1962Plan))) := by
 simp [employerCost];grind

def reached (q : Contract) :=
 q.started.year ≤ 2025 && q.monthsThisYear > 0 && q.monthsThisYear ≤ 12 &&
 q.priorExclusions ≤ q.investmentAfterAnyPriorDistribution &&
 (q.started.year<2025 || (q.started.month+q.monthsThisYear≤13 && q.priorExclusions==0)) &&
 match q.duration with
 | .fixed n => n==q.guaranteedMonths && n≥q.monthsThisYear
 | _ => true
def periodic (ca : Bool) (x : Contract × Nat) : Option Nat :=
 if reached x.1 then (treatment ca (.monthly x.1 x.2)).map Prod.fst else none
theorem aggregate_cost (ca : Bool) (x : Contract × Nat) (v : Nat) :
 periodic ca x = some v ↔ simple x.1 ∧ reached x.1 ∧
 v=receipts x.1-(taxFree x.1 + (if ca then x.2 else 0)) := by
 cases ca <;> simp [periodic,treatment,settlement,recover] <;> grind

structure Ratio where
 gross : Nat
 investmentAsAdjusted : Nat
 expectedReturn : Nat
 unrecoveredCost : Nat
 deriving Repr,ToJson,FromJson
def ratio72 (x : Ratio) := ratioExclusion x.gross x.investmentAsAdjusted x.expectedReturn x.unrecoveredCost
theorem exclusion_caps (x : Ratio) (v : Nat) :
 ratio72 x = some v ↔
 let f := (2*x.gross*x.investmentAsAdjusted+x.expectedReturn)/(2*x.expectedReturn)
 x.expectedReturn>0 ∧ v≤x.gross ∧ v≤x.unrecoveredCost ∧ v≤f ∧
 (v=x.gross ∨ v=x.unrecoveredCost ∨ v=f) := by
 simp [ratio72,ratioExclusion];grind
def summer (day : Nat) : AnnuityElection := ⟨⟨1986,7,day⟩,true,true⟩
def mission : EarlierPremium := ⟨1963,false,true,true,false,false⟩
end TaxLaw.ReceiptsLaw
