import TaxLaw.InsuranceRatesAtIssue
namespace TaxLaw.DefinitionLaw
open Lean
structure Floors where
 minimumCVAT : Nat
 singleGuideline : Nat
 levelGuideline : Nat
 deriving Repr,DecidableEq,ToJson
structure Guaranteed where
 book : RateBook
 guaranteedRateAtIssue : Nat
 qualified20PayVerified : Bool
 deriving Repr,ToJson,FromJson
/-- Contracts in effect before 2021 retain the earlier formula.
    §7702(i) still cites (b)(2). Stop for the post-2020 special case
    pending interpretation of the relocation of the 4% to (b)(3). -/
def prescribed (p : Guaranteed) : Option Floors :=
 let g:=p.guaranteedRateAtIssue
 if p.book.issueYear<1985 then none
 else if p.book.issueYear≤2020 then
   some ⟨max g (if p.qualified20PayVerified then 300 else 400),max g 600,max g 400⟩
 else if p.qualified20PayVerified then none else
   (rateFor p.book).map fun v => ⟨max g (min v 400),max g (min v 400+200),max g (min v 400)⟩
theorem different_minima (p : Guaranteed) (v : Floors) :
  prescribed p=some v ↔
   (p.book.issueYear≥1985 ∧ p.book.issueYear<2021 ∧
    v.minimumCVAT=max p.guaranteedRateAtIssue (if p.qualified20PayVerified then 300 else 400) ∧
    v.singleGuideline=max p.guaranteedRateAtIssue 600 ∧ v.levelGuideline=max p.guaranteedRateAtIssue 400) ∨
   (p.book.issueYear≥2021 ∧ ¬p.qualified20PayVerified ∧
    ∃ r, rateFor p.book=some r ∧ v.minimumCVAT=max p.guaranteedRateAtIssue (min r 400) ∧
      v.singleGuideline=max p.guaranteedRateAtIssue (min r 400+200) ∧ v.levelGuideline=v.minimumCVAT) := by
  cases v; cases t:rateFor p.book <;> simp [prescribed,t] <;> grind

def benefitBounds (x : Nat × Nat × Nat) :=
  (max 95 (min 100 x.1), min x.2.1 x.2.2)
theorem assumed_at_maturity (x : Nat × Nat × Nat) (v : Nat × Nat) :
 some (benefitBounds x)=some v ↔ v.1≥95 ∧ v.1≤100 ∧
   (x.1<95 → v.1=95) ∧ (x.1>100 → v.1=100) ∧ (95≤x.1→x.1≤100→v.1=x.1) ∧
   v.2≤x.2.1 ∧ v.2≤x.2.2 ∧ (v.2=x.2.1 ∨ v.2=x.2.2) := by
   cases v;simp [benefitBounds];omega

structure Costs where
 specifiedInContract : Bool
 nonMortalityCharge : Nat
 reasonableAndExpectedGivenCompanyOrRequiredIndustryExperience : Bool
 mortality : Nat
 mortalityReasonable : Bool
 meetsRegulatoryRequirements : Bool
 prevailingNAICOrPermittedOlderTableLimit : Nat
 deriving Repr,ToJson,FromJson
def includibleCost (x : Costs) : Option (Nat × Nat) :=
 if x.mortalityReasonable && (x.meetsRegulatoryRequirements || x.mortality≤x.prevailingNAICOrPermittedOlderTableLimit)
 then some (x.mortality,if x.specifiedInContract && x.reasonableAndExpectedGivenCompanyOrRequiredIndustryExperience
                       then x.nonMortalityCharge else 0) else none
theorem specified_and_reasonable (x : Costs) (v : Nat × Nat) :
 includibleCost x=some v ↔ x.mortalityReasonable ∧ v.1=x.mortality ∧
 (x.meetsRegulatoryRequirements ∨ x.mortality≤x.prevailingNAICOrPermittedOlderTableLimit) ∧
 v.2=(if x.specifiedInContract ∧ x.reasonableAndExpectedGivenCompanyOrRequiredIndustryExperience then x.nonMortalityCharge else 0) := by
  cases v;unfold includibleCost;grind
end TaxLaw.DefinitionLaw
