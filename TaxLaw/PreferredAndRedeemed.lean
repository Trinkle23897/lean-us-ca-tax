import TaxLaw.RelatedDividends
namespace TaxLaw.ReplacementLaw
open Lean
open California (Date)
inductive ExceptionTest where
 | redemption (redemptionOr356Dividend partial302e nonProRata option318a4or304a contraryRegulation : Bool)
 | affiliated (qualifying243 priorOutsideEarnings accruedOutside contraryRegulation : Bool)
 | fromCreation (allHeld inconsistentWithPurpose : Bool)
    (earlierEarningsSourcesMetBothOwnershipAndAccrualContinuously : List Bool)
 | disqualified (preferred decliningAtIssue highIssue avoids1059 deductionLossPlan regulatedNonpreferred : Bool)
 deriving Repr,ToJson,FromJson
def outsideDays : ExceptionTest → Bool
 | .redemption r p n o c=>r && (p || n || o) && !c
 | .affiliated q e a c=>q && !e && !a && !c
 | .fromCreation h b ps=>h && !b && ps.all id
 | .disqualified p d i a j t=>(p && (d || i || (a && j))) || (!p && t)
def Branch : ExceptionTest → Prop
 | .redemption r p n o c=>¬c ∧ r ∧ (p ∨ n ∨ o)
 | .affiliated q e a c=>q ∧ ¬(e ∨ a ∨ c)
 | .fromCreation h b ps=> (∀ e∈ps,e=true) ∧ ¬b ∧ h
 | .disqualified p d i a j t=> (p ∧ (d ∨ i ∨ (a ∧ j))) ∨ (¬p ∧ t)
theorem order_eligibility (p : ExceptionTest) (v : Bool) :
 some (outsideDays p)=some v ↔ (v=true ↔ Branch p) := by
 rw [yes_no];cases p <;>simp [outsideDays,Branch] <;>grind only

-- The actual annualized return and stated payments must reflect the
-- correct period. Expose the denominator and the aggregate ceiling.
structure Preferred where
  fixedDividendAtLeastAnnually : Bool
  inArrearsWhenAcquired : Bool
  annualAmountOnlyFromDividends : Nat
  adjustedBasis : Nat
  liquidationPreference : Nat
  paidWhileHeld : Nat
  wouldPayAtStatedRate : Nat
  reductionsPreviouslyMade : Nat
  moreThanFiveYearsAfterRiskDayRules : Bool
  disposed : Bool
 deriving Repr,ToJson,FromJson
def rateBase (s : Preferred) := min s.adjustedBasis s.liquidationPreference
def fixed (p : Preferred) :=
 p.fixedDividendAtLeastAnnually && !p.inArrearsWhenAcquired && 100*p.annualAmountOnlyFromDividends≤15*rateBase p
def preference (p : Preferred) : Option (Bool × Bool × Option Nat) :=
 if 0<rateBase p then
  some (fixed p, fixed p && p.moreThanFiveYearsAfterRiskDayRules,
    if fixed p && !p.moreThanFiveYearsAfterRiskDayRules && p.disposed then
        some (p.paidWhileHeld-p.wouldPayAtStatedRate-p.reductionsPreviouslyMade) else none)
 else none
theorem qualified_preferred (p : Preferred) (v : Bool × Bool × Option Nat) :
 preference p=some v ↔ rateBase p>0 ∧
 (v.1=true ↔ p.fixedDividendAtLeastAnnually ∧ ¬p.inArrearsWhenAcquired ∧
    20*p.annualAmountOnlyFromDividends≤3*rateBase p) ∧
 (v.2.1=true ↔ v.1 ∧ p.moreThanFiveYearsAfterRiskDayRules) ∧
 (v.2.2.isSome ↔ v.1 ∧ ¬v.2.1 ∧ p.disposed) ∧
 (v.2.2.isSome → v.2.2=some (p.paidWhileHeld-(p.wouldPayAtStatedRate+p.reductionsPreviouslyMade))) := by
 have x:fixed p ↔ p.fixedDividendAtLeastAnnually ∧ ¬p.inArrearsWhenAcquired ∧
    20*p.annualAmountOnlyFromDividends≤3*rateBase p:=by simp [fixed];grind
 rw [←x]
 rcases v with ⟨a,b,_|k⟩ <;>simp [preference] <;>grind

def noticeDay (x : Date × Date × Date) :=
 if [x.1,x.2.1,x.2.2].all Date.valid then some (min x.1.stamp (min x.2.1.stamp x.2.2.stamp)) else none
theorem first_notice (x : Date × Date × Date) (d : Nat) :
 noticeDay x=some d ↔ x.1.valid ∧ x.2.1.valid ∧ x.2.2.valid ∧
   d≤x.1.stamp ∧ d≤x.2.1.stamp ∧ d≤x.2.2.stamp ∧ d∈[x.1.stamp,x.2.1.stamp,x.2.2.stamp] := by
 simp [noticeDay];grind
def samplePreferred : Preferred:=⟨true,false,1500,12000,10000,3500,2900,100,false,true⟩
end TaxLaw.ReplacementLaw
