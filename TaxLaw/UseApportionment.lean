import TaxLaw.NonprofitUse
namespace TaxLaw.WelfareLand
open SourceReading Procedure Merchants Lean
structure Portion where
  numerator : Nat
  denominator : Nat
  deriving DecidableEq,Repr,ToJson,FromJson
def proper (x : Portion) := x.denominator>0 && x.numerator≤x.denominator

inductive Basis where
 | all | stateIncome | exemptIncome | exemptTime
 deriving DecidableEq,Repr,ToJson
structure MixedUse where
  ordinaryEntitlement : Nonprofit
  useIncomeSubjectToFederalUBIT : Bool
  welfarePropertyIncomeNotLinkedToParticularUse : Portion
  californiaExemptIncome : Portion
  exemptIncomeOnAffectedPart : Portion
  exemptNonIncomeActivity : Bool
  exemptNonIncomeTimeOnAffectedPart : Portion
  entirePropertyDollars : Nat
  reasonablyIdentifiedPartDollars : Option Nat
  restFullyExemptAndAllocationReviewed : Bool
  deriving Repr,ToJson,FromJson
def statewide (q : MixedUse) :=
 let g := q.welfarePropertyIncomeNotLinkedToParticularUse
 decide (3*g.denominator < 4*g.numerator)
def method (q : MixedUse) :=
 if !q.useIncomeSubjectToFederalUBIT then Basis.all
 else if statewide q then .stateIncome
 else if q.exemptNonIncomeActivity then .exemptTime else .exemptIncome
def exemptShare (q : MixedUse) :=
 match method q with
 | .all => Portion.mk 1 1
 | .stateIncome => q.californiaExemptIncome
 | .exemptIncome => q.exemptIncomeOnAffectedPart
 | .exemptTime => q.exemptNonIncomeTimeOnAffectedPart
def affected (q : MixedUse) :=
 if method q == .stateIncome then q.entirePropertyDollars
 else q.reasonablyIdentifiedPartDollars.getD q.entirePropertyDollars
theorem exact_three_quarters (p : MixedUse)
 (h : 4*p.welfarePropertyIncomeNotLinkedToParticularUse.numerator=
          3*p.welfarePropertyIncomeNotLinkedToParticularUse.denominator) :
 statewide p=false := by simp [statewide,h]
structure Estimate where
  measure : Basis
  allocatedValue : Nat
  exemptPartRatio : Portion
  taxableValueNumerator : Nat
  taxableValueDenominator : Nat
  deriving Repr,DecidableEq,ToJson
def assess (q : MixedUse) : Except String Estimate := do
 if !q.restFullyExemptAndAllocationReviewed || !primary q.ordinaryEntitlement then
   throw "No affirmative ordinary entitlement established. Review status and other routes."
 let x := exemptShare q
 let v := affected q
 if !proper x || (q.useIncomeSubjectToFederalUBIT && !proper q.welfarePropertyIncomeNotLinkedToParticularUse) ||
     v>q.entirePropertyDollars then throw "Review scope, actual income, time and denominator."
 return ⟨method q,v,x,v*(x.denominator-x.numerator),x.denominator⟩
def occupiedPart (unallocated : Nat) : MixedUse :=
 ⟨hospitalExample,true,⟨unallocated,10000⟩,⟨9,10⟩,⟨3,5⟩,true,⟨45,60⟩,1000000,some 300000,true⟩
def timeOrEarnings : Article "CA:214.05" :=
  ⟨onFacts assess⟩
end TaxLaw.WelfareLand
