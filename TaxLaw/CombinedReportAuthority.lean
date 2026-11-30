import TaxLaw.StateSourcesOfGroups
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Parties Dividend)
deriving instance Repr,ToJson,FromJson for Parties,Dividend

inductive Inquiry where
  | sameInterests | unfairPrice | controlledCorporations | rules
  deriving DecidableEq

structure AgencyAction where
  relations : Parties
  taxableDoingBusinessCorporation : Bool
  reportingCorporation : Bool
  properIncomeFinding : Bool
  combinedRequired25101or25110 : Bool
  regulationNeededDuringOrAfter : Bool
  wouldChangeGroup : Bool
  wouldImportPostExitItems : Bool
  deriving Repr,ToJson,FromJson

inductive Authority where
  | noGrant | allowOrOrderCombinedDataAndTaxAsOneOrReallocate
  | requireFactsAssessHereConsideringFairProfits
  | requireConsolidatedData | requireDataAndAssessEitherOrEquitablyAdjust
  | necessaryAdministration | forbiddenRegulation
  deriving DecidableEq,Repr,ToJson

def powerOf (p : Inquiry) (x : AgencyAction) : Authority :=
  let b := x.relations
  match p with
  | .sameInterests =>
      if Multistate.mayCombine {b with necessaryToReflectOrPreventEvasion:=x.properIncomeFinding}
      then .allowOrOrderCombinedDataAndTaxAsOneOrReallocate else .noGrant
  | .unfairPrice =>
      if x.taxableDoingBusinessCorporation && b.benefitsInsiderBelowFair && b.necessaryToReflectOrPreventEvasion
      then .requireFactsAssessHereConsideringFairProfits else .noGrant
  | .controlledCorporations =>
      if !x.reportingCorporation || b.entities<2 || !b.corporateControlEitherDirection then .noGrant
      else if b.necessaryToReflectOrPreventEvasion then .requireDataAndAssessEitherOrEquitablyAdjust
      else .requireConsolidatedData
  | .rules =>
      if x.wouldChangeGroup || x.wouldImportPostExitItems then .forbiddenRegulation
      else if x.combinedRequired25101or25110 && x.regulationNeededDuringOrAfter then .necessaryAdministration
      else .noGrant

def invoked (p : Inquiry) (x : AgencyAction) : Prop :=
  match p with
  | .sameInterests => 2≤x.relations.entities ∧ x.relations.commonInterestsControl ∧ x.properIncomeFinding
  | .unfairPrice => x.taxableDoingBusinessCorporation ∧ x.relations.benefitsInsiderBelowFair ∧
     x.relations.necessaryToReflectOrPreventEvasion
  | .controlledCorporations => x.reportingCorporation ∧ 2≤x.relations.entities ∧
     x.relations.corporateControlEitherDirection
  | .rules => (x.combinedRequired25101or25110 ∧ x.regulationNeededDuringOrAfter) ∨
               x.wouldChangeGroup ∨ x.wouldImportPostExitItems

def limited (p : Inquiry) (x : AgencyAction) : Prop :=
  (p=.controlledCorporations ∧ ¬x.relations.necessaryToReflectOrPreventEvasion) ∨
  (p=.rules ∧ (x.wouldChangeGroup ∨ x.wouldImportPostExitItems))

def ordinaryPower : Inquiry → Authority
  | .sameInterests => .allowOrOrderCombinedDataAndTaxAsOneOrReallocate
  | .unfairPrice => .requireFactsAssessHereConsideringFairProfits
  | .controlledCorporations => .requireDataAndAssessEitherOrEquitablyAdjust
  | .rules => .necessaryAdministration

def reducedPower (p : Inquiry) : Authority :=
  if p=.controlledCorporations then .requireConsolidatedData else .forbiddenRegulation

theorem powers_and_limits (p : Inquiry) (x : AgencyAction) (v : Authority) :
   some (powerOf p x)=some v ↔
     Rules.Clauses (invoked p x) (limited p x) .noGrant (ordinaryPower p) (reducedPower p) v := by
  cases p <;> simp [Rules.Clauses,powerOf,invoked,limited,ordinaryPower,reducedPower,Multistate.mayCombine] <;> grind

/-- Section 25106(a)(1) preserves the dividend for §24345 even
    when it is eliminated from ordinary combined income and §24344. -/
structure InterGroup where
  dividend : Dividend
  hypotheticalUnitaryWithoutAnyCATaxpayer : Nat
  deriving Repr,ToJson,FromJson

def survivingDividend (x : InterGroup) :=
  let p := x.dividend
  let taken := Multistate.eliminate p
  if x.hypotheticalUnitaryWithoutAnyCATaxpayer>p.paidFromDescribedEarningsIncludingHypothetical
  then none else some (taken,p.dividend-taken,p.dividend)

theorem elimination_exception (x : InterGroup) (v : Nat × Nat × Nat) :
  survivingDividend x=some v ↔
   let d := x.dividend
   let covered := d.unitaryReportingNowOrHistorically ∧
           (d.toLaterFormed → d.continuousMembershipSinceFormation ∧ ¬d.ftbEvasionDenial)
   x.hypotheticalUnitaryWithoutAnyCATaxpayer≤d.paidFromDescribedEarningsIncludingHypothetical ∧
   v.1=(if covered then min d.dividend d.paidFromDescribedEarningsIncludingHypothetical else 0) ∧
   v.1+v.2.1=d.dividend ∧ v.2.2=d.dividend := by
  obtain ⟨a,b,c⟩ := v
  simp [survivingDividend,Multistate.eliminate];grind

def action : AgencyAction := ⟨⟨2,true,true,true,true,true⟩,true,true,true,true,true,false,false⟩
end TaxLaw.CompanyGroupLaw
