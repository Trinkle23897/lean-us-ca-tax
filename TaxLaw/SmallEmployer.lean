import TaxLaw.CafeteriaElections
namespace TaxLaw.ExclusionLaw
open Lean
-- Figures cover business days, the predecessor and one person
-- under §§52(a),(b) and 414(n),(o). No rounding of averages.
structure Size where
  totalEmployeesSummedByDay : Nat
  days : Nat
  deriving Repr,ToJson,FromJson

def small (x : Size) := x.days>0 && x.totalEmployeesSummedByDay≤100*x.days
def grown (x : Size) := x.days>0 && x.totalEmployeesSummedByDay<200*x.days
structure SimpleOffer where
 precedingComplete : Option Size
 secondPrecedingComplete : Option Size
 reasonablyExpectedCurrent : Size
 establishedPlanWhileEligibleAndSameCoveredTrade : Bool
 completeRelevantPriorAverages : List Size
 deriving Repr,ToJson,FromJson
def qualifiesEmployer (x : SimpleOffer) :=
 let direct := match x.precedingComplete with
 | none => small x.reasonablyExpectedCurrent
 | some q => small q || x.secondPrecedingComplete.any small
 direct || (x.establishedPlanWhileEligibleAndSameCoveredTrade &&
          !x.completeRelevantPriorAverages.isEmpty && x.completeRelevantPriorAverages.all grown &&
          x.precedingComplete.all grown && x.secondPrecedingComplete.all grown)
abbrev WithinHundred (x : Size) : Prop := 0<x.days ∧ x.totalEmployeesSummedByDay≤100*x.days
abbrev BelowTwoHundred (x : Size) : Prop := 0<x.days ∧ x.totalEmployeesSummedByDay<200*x.days
def Offering (x : SimpleOffer) : Prop :=
 (if x.precedingComplete.isNone then WithinHundred x.reasonablyExpectedCurrent
   else (∃ s, (x.precedingComplete=some s ∨ x.secondPrecedingComplete=some s) ∧ WithinHundred s)) ∨
 (x.establishedPlanWhileEligibleAndSameCoveredTrade ∧ x.completeRelevantPriorAverages≠[] ∧
   (∀ s∈x.completeRelevantPriorAverages, BelowTwoHundred s) ∧
   (∀ s, x.precedingComplete=some s ∨ x.secondPrecedingComplete=some s → BelowTwoHundred s))
theorem small_or_continuing (x : SimpleOffer) (v : Bool) :
 some (qualifiesEmployer x)=some v ↔ (v=true ↔ Offering x) := by
 cases a : x.precedingComplete <;> cases b : x.secondPrecedingComplete <;>
  simp [qualifiesEmployer,Offering,small,grown,WithinHundred,BelowTwoHundred,a,b,sameAnswer v] <;> grind

def employed (n : Nat) : SimpleOffer :=
 ⟨some ⟨n,240⟩,some ⟨43200,240⟩,⟨0,0⟩,true,[⟨21600,240⟩,⟨43200,240⟩,⟨n,240⟩]⟩

structure PlanEntry where
  hoursLastPlanYear : Nat
  ageByClose : Nat
  serviceMonthsAsOfTestingDate : Nat
  excludedByBargainingAndGoodFaithOr410b3C : Bool
  eligible : Bool
  canElectAllSubjectToTerms : Bool
  highlyCompensated414qOrKey416i : Bool
  compensation414s : Nat
  salaryReduction : Nat
  guaranteedQualifiedContribution : Nat
  deriving Repr,ToJson,FromJson

inductive SimpleTerms
 | uniform (basisPoints : Nat)
 | matchFormula (noHigherMatchingRateAtAnyLevelForFavoredStaff : Bool)
 deriving Repr,ToJson,FromJson
structure Design where
   terms : SimpleTerms
   minimumAge : Nat
   minimumServiceMonths : Nat
   deriving Repr,ToJson,FromJson

def validDesign (p : Design) :=
 p.minimumAge≤21 && p.minimumServiceMonths≤12 && match p.terms with
 | .uniform rate => rate≥200
 | .matchFormula uniform => uniform
def mustOffer (p : Design) (e : PlanEntry) :=
 e.hoursLastPlanYear≥1000 && e.ageByClose≥p.minimumAge &&
 e.serviceMonthsAsOfTestingDate≥p.minimumServiceMonths &&
 !e.excludedByBargainingAndGoodFaithOr410b3C
def meetsRate (p : Design) (e : PlanEntry) : Bool := match p.terms with
 | .uniform r => 10000*e.guaranteedQualifiedContribution≥r*e.compensation414s
 | .matchFormula _ =>
     100*e.guaranteedQualifiedContribution≥min (6*e.compensation414s) (200*e.salaryReduction)
def eachOffer (p : Design) (e : PlanEntry) :=
 if e.eligible then e.canElectAllSubjectToTerms && (e.highlyCompensated414qOrKey416i || meetsRate p e)
 else !mustOffer p e
def Provided (p : Design) (e : PlanEntry) : Prop :=
 ((1000≤e.hoursLastPlanYear ∧ p.minimumAge≤e.ageByClose ∧
      p.minimumServiceMonths≤e.serviceMonthsAsOfTestingDate ∧
      ¬e.excludedByBargainingAndGoodFaithOr410b3C) → e.eligible) ∧
 (e.eligible → e.canElectAllSubjectToTerms) ∧
 (e.eligible ∧ ¬e.highlyCompensated414qOrKey416i → match p.terms with
  | .uniform r => 10000*e.guaranteedQualifiedContribution≥r*e.compensation414s
  | .matchFormula _ => 100*e.guaranteedQualifiedContribution≥6*e.compensation414s ∨
                        e.guaranteedQualifiedContribution≥2*e.salaryReduction)
theorem participation (p : Design) (e : PlanEntry) : eachOffer p e ↔ Provided p e := by
 cases q : p.terms <;> cases h : e.eligible <;>
 simp [eachOffer,mustOffer,meetsRate,Provided,q,h] <;> grind
end TaxLaw.ExclusionLaw
