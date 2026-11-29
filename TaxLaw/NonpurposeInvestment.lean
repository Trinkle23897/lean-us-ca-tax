import TaxLaw.ApplicablePrivateRules
namespace TaxLaw.BondLaw
open Lean
open Issue
inductive Underlier where
 | security165 | obligation | annuity | investmentType
 | exemptBond (specified57 : Bool)
 | familyRental (inJurisdiction courtApprovedOrOrdered : Bool)
 | prepaidGasSupply (qualified : Bool)
 | other
 deriving Repr,DecidableEq,FromJson,ToJson
structure Property where
 inIssuePrivate : Bool
 anySpecifiedInIssue : Bool
 investment : Underlier
 reasonablyExpectedAtIssue : Bool
 intentionallyAcquiredOrReplaced : Bool
 acquisitionOrReplacementDirectlyOrIndirectly : Bool
 materiallyHigherDuringTermBasedOnIssuePrice : Bool
 deriving Repr,FromJson,ToJson
def investmentType (x : Property) := match x.investment with
 | .exemptBond t=>t && !x.anySpecifiedInIssue
 | .familyRental i c => !x.inIssuePrivate && !i && !c
 | .prepaidGasSupply c=>!c
 | .other=>false
 | _=>true
def higherUse (x : Property) :=
 x.acquisitionOrReplacementDirectlyOrIndirectly && (x.reasonablyExpectedAtIssue || x.intentionallyAcquiredOrReplaced) &&
 x.materiallyHigherDuringTermBasedOnIssuePrice && investmentType x
def InvestmentRule (x : Property) : Prop := match x.investment with
 | .other=>False
 | .prepaidGasSupply c=>¬c
 | .familyRental i c => ¬(x.inIssuePrivate ∨ i ∨ c)
 | .exemptBond t=>¬x.anySpecifiedInIssue ∧ t
 | _=>True
theorem subsequent_intent (x : Property) (v : Bool) :
 some (higherUse x)=some v ↔
 (v ↔ x.materiallyHigherDuringTermBasedOnIssuePrice ∧ InvestmentRule x ∧
 x.acquisitionOrReplacementDirectlyOrIndirectly ∧ (x.intentionallyAcquiredOrReplaced ∨ x.reasonablyExpectedAtIssue)) := by
 cases k:x.investment <;>simp [higherUse,investmentType,InvestmentRule,k,ExclusionLaw.sameAnswer v] <;>grind
def fails148 (x : Arbitrage × Nat × Bool) := arbitrage x.1 x.2.1 x.2.2
theorem residual_allowance (x : Arbitrage × Nat × Bool) (v : Bool) :
 some (fails148 x)=some v ↔
 (¬v ↔ (x.1.higherReserveApproved ∨ x.1.reserveFund≤x.2.1/10) ∧
 x.1.usedOrExpectedHigherYieldNotExcepted≤min (x.2.1/20) 100000 ∧
 (x.2.2 ∨ x.1.paymentCompliantOrExcepted)) := by
 simp [fails148,arbitrage,ExclusionLaw.sameAnswer v];grind
theorem registered_or_exempt (x : Compliance) (v : Bool) :
 some (general149 x)=some v ↔
 (v ↔ (x.publicType → x.maturesAfterYear → x.registeredForm) ∧
 (∀ n,x.daysUntilRefundedRedemption=some n → n≤90) ∧
 ¬x.federalGuaranteeNotExcepted ∧ x.reportingMetAfterRelief ∧ ¬x.disallowedPooledOrHedge) := by
 cases t:x.daysUntilRefundedRedemption <;>simp [general149,t,ExclusionLaw.sameAnswer v] <;>grind
end TaxLaw.BondLaw
