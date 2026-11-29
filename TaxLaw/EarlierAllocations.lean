import TaxLaw.CreditProgramPlan
namespace TaxLaw.FinancingLaw
open Lean
inductive StatePart
 | owner | corporate | insurer
 deriving DecidableEq,Repr,ToJson,FromJson
structure AllocationDate where
 applicableDay : Date
 taxableYearStarts : Date
 federal42StillInForce : Bool
 amendment1222IsAffiliateAssignment1 : Bool
 deriving Repr,ToJson,FromJson
structure ProvisionDates where
 continuesUnderExpressRule : Bool
 expressSavingForUnusedCredits : Bool
 amendment1993Applicable? : Option Bool
 extension11407a : Bool
 accelerate11407c : Bool
 deriving DecidableEq,Repr,ToJson
def effectiveDates (part : StatePart) (x : AllocationDate) : Option ProvisionDates :=
 let ins:=part==.insurer
 if !x.applicableDay.valid || !x.taxableYearStarts.valid then none
 else some ⟨x.federal42StillInForce && (ins || x.applicableDay.stamp≥19901201),!ins,
  if ins then none else some (decide (x.taxableYearStarts.year≥
      (if part==.corporate && x.amendment1222IsAffiliateAssignment1 then 1993 else 1994))),
  decide (x.applicableDay.year>(if ins then 1993 else 1989)),false⟩
theorem effective_and_saving (part : StatePart) (x : AllocationDate) (v : ProvisionDates) :
 effectiveDates part x=some v ↔ x.applicableDay.valid ∧ x.taxableYearStarts.valid ∧
 (v.continuesUnderExpressRule ↔ x.federal42StillInForce ∧ (part=.insurer ∨ x.applicableDay.stamp≥19901201)) ∧
 (v.expressSavingForUnusedCredits ↔ part≠.insurer) ∧
 (if part=.insurer then v.amendment1993Applicable?=none else
  v.amendment1993Applicable?=some (decide (x.taxableYearStarts.year≥
   if part=.corporate ∧ x.amendment1222IsAffiliateAssignment1 then 1993 else 1994))) ∧
 (v.extension11407a ↔ x.applicableDay.year≥1990 ∧ (part=.insurer → x.applicableDay.year≥1994)) ∧
 ¬v.accelerate11407c := by
 cases part <;> cases h:x.amendment1222IsAffiliateAssignment1 <;>
   cases v <;>simp [effectiveDates,h] <;>grind
structure Transition where
 allocatedFederal1989 : Bool
 requestsStateFor1990 : Bool
 firstPlacedYear : Nat
 meetsPreferencesAndRequirementsJ3 : Bool
 conflictsWithPreAmendments1990 : Bool
 stateAward1989IncludesUnused87or88 : Bool
 creditStartYear : Nat
 deriving Repr,ToJson,FromJson
def transition1990 (x : Transition) :=
 let p:=x.allocatedFederal1989 && x.requestsStateFor1990 && x.firstPlacedYear≥1990 && x.meetsPreferencesAndRequirementsJ3
 (p,p && x.conflictsWithPreAmendments1990,!x.stateAward1989IncludesUnused87or88 || x.creditStartYear≥1990)
theorem transitional_awards (x : Transition) (v : Bool × Bool × Bool) :
 some (transition1990 x)=some v ↔
 (v.1 ↔ x.allocatedFederal1989 ∧ x.requestsStateFor1990 ∧ x.firstPlacedYear≥1990 ∧ x.meetsPreferencesAndRequirementsJ3) ∧
 (v.2.1 ↔ v.1 ∧ x.conflictsWithPreAmendments1990) ∧
 (v.2.2 ↔ x.stateAward1989IncludesUnused87or88 → x.creditStartYear>1989) := by
 rcases v with ⟨a,b,c⟩;simp [transition1990,ExclusionLaw.sameAnswer a,ExclusionLaw.sameAnswer b,ExclusionLaw.sameAnswer c];grind
-- Distinguish voluntary review, certification and copy duties,
-- FTB §42(l) reporting and rulemaking exemption.
structure AgencyProcess where
 passThrough : Bool
 committeeFinalToSponsor : Bool
 finalForwardedToAllTaxpayers : Bool
 checksCPACalculationsAndAmountAgainstCommitteeRules : Bool
 honorsEvery42Election : Bool
 reports42lToFTB : Bool
 necessaryOrAppropriateCommitteeRule : Bool
 deriving Repr,ToJson,FromJson
def agencyProcess (x : AgencyProcess) :=
 (x.committeeFinalToSponsor && (!x.passThrough || x.finalForwardedToAllTaxpayers) &&
  x.honorsEvery42Election && x.reports42lToFTB,x.necessaryOrAppropriateCommitteeRule)
theorem optional_audit_and_exempt_rules (x : AgencyProcess) (v : Bool × Bool) :
 some (agencyProcess x)=some v ↔
 (v.1 ↔ x.committeeFinalToSponsor ∧ (x.passThrough → x.finalForwardedToAllTaxpayers) ∧
   x.honorsEvery42Election ∧ x.reports42lToFTB) ∧
 v.2=x.necessaryOrAppropriateCommitteeRule := by
 rcases v with ⟨a,b⟩;simp [agencyProcess,ExclusionLaw.sameAnswer a];grind
end TaxLaw.FinancingLaw
