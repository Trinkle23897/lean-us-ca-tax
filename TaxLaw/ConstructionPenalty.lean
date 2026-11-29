import TaxLaw.ConstructionSchedule
namespace TaxLaw.BondLaw
open Lean
structure Termination where
 ordinaryElectionDay : Nat
 temporaryEnds : Nat
 substantialCompletion : Nat
 unspentAtEffectiveEnd : Nat
 temporaryThroughEffectiveEndInHundredthsOfYear : Nat
 currentPaymentCents : Nat
 paidDay : Nat
 restrictedYieldOrNoninvestmentExemptBond : Bool
 unusedRedeemedAtFirstCall : Bool
 specialElectionOnIdentifiedFunds? : Option Nat
 deriving Repr,FromJson,ToJson
def effectiveEnd (x : Termination) := x.specialElectionOnIdentifiedFunds?.getD x.temporaryEnds
def earlyValid (x : Termination) :=
 x.specialElectionOnIdentifiedFunds?.all (fun d=> x.ordinaryElectionDay≤d &&
   x.substantialCompletion≤d && d<x.temporaryEnds && d≤x.substantialCompletion+90)
def terminationCents (x : Termination) :=
 (3*x.unspentAtEffectiveEnd*x.temporaryThroughEffectiveEndInHundredthsOfYear+50)/100
def terminate (x : Termination) :=
 (terminationCents x,earlyValid x && x.ordinaryElectionDay≤min x.temporaryEnds x.substantialCompletion+90 &&
   x.currentPaymentCents≥terminationCents x && x.paidDay≤effectiveEnd x+90 &&
   x.restrictedYieldOrNoninvestmentExemptBond && x.unusedRedeemedAtFirstCall)
theorem timely_termination (x : Termination) (v : Nat × Bool) :
 some (terminate x)=some v ↔
 v.1=terminationCents x ∧
 (v.2 ↔ earlyValid x ∧ x.ordinaryElectionDay≤x.temporaryEnds+90 ∧ x.ordinaryElectionDay≤x.substantialCompletion+90 ∧
    v.1≤x.currentPaymentCents ∧ x.paidDay≤effectiveEnd x+90 ∧
    x.restrictedYieldOrNoninvestmentExemptBond ∧ x.unusedRedeemedAtFirstCall) := by
 rcases v with ⟨a,b⟩;simp [terminate,ExclusionLaw.sameAnswer b];grind
-- 26 CFR §1.148-7(l)(4), City I. The amount for the
-- termination payment is all $1.5m then unspent, including
-- the $500k still expected to be spent on the project.
def cityI (paid : Nat) : Termination := ⟨1120,1096,1200,1500000,300,paid*100,1186,true,true,none⟩
theorem city_i_at_three_years :
 terminate (cityI 135000)=(13500000,true) ∧ terminate (cityI 90000)=(13500000,false) := by decide +kernel
structure HalfYear where
 number : Nat
 figure : SpendingDate
 validOriginalElection : Bool
 afterLatestMaturityIncludingRefunding : Bool
 followsValidTermination : Bool
 onlyReasonableQualifyingRetainageLeftAtTwoYears : Bool
 paidCents : Nat
 daysSincePeriodClose : Nat
 deriving Repr,FromJson,ToJson
def duePercent : Nat → Nat
 | 0=>0 | 1=>10 | 2=>45 | 3=>75 | _=>100
def semiannualCents (x : HalfYear) :=
 if (x.number=4 ∨ x.number=5) ∧ x.onlyReasonableQualifyingRetainageLeftAtTwoYears then 0
 else (3*shortfall (duePercent x.number) x.figure+100)/200
def penaltyInstead (x : HalfYear) :=
 if x.number==0 || !x.validOriginalElection || x.afterLatestMaturityIncludingRefunding || x.followsValidTermination then none
 else
 let c:=semiannualCents x
 some (c,c==0 || (x.paidCents≥c && x.daysSincePeriodClose≤90))
theorem penalty_for_period (x : HalfYear) (v : Nat × Bool) :
 penaltyInstead x=some v ↔ x.number>0 ∧ x.validOriginalElection ∧
 ¬x.afterLatestMaturityIncludingRefunding ∧ ¬x.followsValidTermination ∧
 v.1=semiannualCents x ∧ (¬v.2 ↔ v.1>0 ∧ (x.paidCents<v.1 ∨ x.daysSincePeriodClose>90)) := by
 rcases v with ⟨a,b⟩;simp [penaltyInstead,ExclusionLaw.sameAnswer b];grind
end TaxLaw.BondLaw
