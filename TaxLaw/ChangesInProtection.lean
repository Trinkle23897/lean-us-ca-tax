import TaxLaw.PayingAndReturningPremiums
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
inductive ChangeTest where
 | accumulation (netSingleAfter : Nat)
 | guideline (paidBefore limitAfter : Nat)
 deriving Repr,ToJson,FromJson
structure BenefitChange where
 policyIssued : Date
 takesEffect : Date
 notPreviouslyReflected : Bool
 reducesBenefits : Bool
 testedBy : ChangeTest
 cashValueBefore : Nat
 maximumSurrenderAtCorridorAfter : Nat
 enhanced72AmountToTest : Nat
 resultingDistributionOrAnticipationAndAdjustmentsVerified : Bool
 deriving Repr,ToJson,FromJson
abbrev beforeYear (p : BenefitChange) (n : Nat) :=
  p.takesEffect.stamp < (ISO.afterMonths p.policyIssued (12*n)).stamp
def corridorExcess (p : BenefitChange) := p.cashValueBefore-p.maximumSurrenderAtCorridorAfter
def firstFive (p : BenefitChange) :=
  match p.testedBy with
  | .accumulation n => p.cashValueBefore-n
  | .guideline a b => max (a-b) (corridorExcess p)
def adjustmentValid (p : BenefitChange) :=
 p.policyIssued.valid && p.takesEffect.valid && (ISO.afterMonths p.policyIssued 60).valid &&
 (ISO.afterMonths p.policyIssued 180).valid && p.policyIssued.stamp≤p.takesEffect.stamp &&
 (p.enhanced72AmountToTest==0 || p.resultingDistributionOrAnticipationAndAdjustmentsVerified)
/-- The second amount is subjected to §72 without (e)(5).
    It need not all be income. -/
def changedTerms (p : BenefitChange) : Option (Bool × Nat) :=
 if !adjustmentValid p then none else
 let cash:=p.enhanced72AmountToTest
 let active:=p.notPreviouslyReflected && p.reducesBenefits && decide (beforeYear p 15)
 some (p.notPreviouslyReflected,if active then
       min cash (if beforeYear p 5 then firstFive p else corridorExcess p) else 0)
theorem early_reduction_ceiling (p : BenefitChange) (v : Bool × Nat) :
  changedTerms p=some v ↔ adjustmentValid p ∧ v.1=p.notPreviouslyReflected ∧
   v.2≤p.enhanced72AmountToTest ∧
   v.2=(if v.1 ∧ p.reducesBenefits ∧ beforeYear p 15 then
      if beforeYear p 5 then min p.enhanced72AmountToTest (firstFive p)
      else min p.enhanced72AmountToTest (corridorExcess p) else 0) := by
  cases v;unfold changedTerms;grind
def changeDay (y : Nat) : BenefitChange :=
 ⟨⟨2020,6,1⟩,⟨2025,5,y⟩,true,true,.accumulation 18000,24000,22000,5000,true⟩
end TaxLaw.DefinitionLaw
