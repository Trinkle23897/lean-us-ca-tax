import TaxLaw.BenefitsThrough540
namespace TaxLaw.DefinitionLaw
open Lean
open California (Date)
inductive BaseProduct where
 | life | ordinaryAnnuity | exempt401Trust | purchasedByExemptTrust
 | plan403a | contract403b | employerInsurer818 | individualRetirement
 | employerForEmployeeOrSpouse | participantDividend404k | separatePolicy
 deriving Repr,DecidableEq,ToJson,FromJson
def kindOf : BaseProduct → Conform.Rider
 | .life => .life
 | .ordinaryAnnuity => .eligibleAnnuity
 | .separatePolicy => .none
 | _ => .excludedAnnuity
inductive Separation where
 | outsideRule | appliesToSection | appliesToTitle
 deriving Repr,DecidableEq,ToJson
/-- The 1996 statute used “this section.” Section 844(f) corrected
    this to “this title” federally, as if in the original Act.
    RTC excludes the §844 amendments to §7702B under both parts. -/
def separate (state amended : Bool) (k : BaseProduct) :=
 if Conform.separateRider amended (kindOf k) then
     if state then Separation.appliesToSection else .appliesToTitle
 else .outsideRule
theorem only_added_terms (ca newRule : Bool) (p : BaseProduct) :
 separate ca newRule p = (if p=.life ∨ (p=.ordinaryAnnuity ∧ newRule) then
         if ca then .appliesToSection else .appliesToTitle else .outsideRule) := by
 cases p <;>simp [separate,Conform.separateRider,kindOf]
structure Charges where
 product : BaseProduct
 issue : Date
 yearBegins : Nat
 qualifiedAdditionalCoverage : Bool
 noSpecialRegulationOverrides : Bool
 chargesAgainstContractValueToDateExceptPremiums : Nat
 thoseThatReducedPremiumsUnder7702f : Nat
 currentCharge : Nat
 currentChargeIncludedUnder72e10 : Nat
 deriving Repr,ToJson,FromJson
structure RiderRules where
 scopeForAdditionalTermsOnly : Separation
 increaseGuidelineLimitBy : Nat
 barredByThisSection213 : Nat
 deriving Repr,DecidableEq,ToJson
def chargeAssumptions (x : Charges) :=
  x.issue.valid && x.issue.year>1996 && x.issue.year≤x.yearBegins && x.noSpecialRegulationOverrides &&
  x.thoseThatReducedPremiumsUnder7702f≤x.chargesAgainstContractValueToDateExceptPremiums &&
  x.currentChargeIncludedUnder72e10≤x.currentCharge &&
  x.currentCharge≤x.chargesAgainstContractValueToDateExceptPremiums
def afterChange (state : Bool) (x : Charges) := !state && x.yearBegins≥2010
/-- A charge against contract value is distinct from a separate
    premium payment. A zero bar establishes no §213 deduction. -/
def termsOfRider (state : Bool) (x : Charges) : Option RiderRules :=
 if !chargeAssumptions x then none else
 let newer:=afterChange state x
 let scope:=separate state newer x.product
 if scope==.outsideRule then some ⟨scope,0,0⟩
 else if newer then some ⟨scope,0,if x.qualifiedAdditionalCoverage then x.currentCharge else 0⟩
 else some ⟨scope,x.chargesAgainstContractValueToDateExceptPremiums-x.thoseThatReducedPremiumsUnder7702f,
          x.currentCharge-(if x.qualifiedAdditionalCoverage then x.currentChargeIncludedUnder72e10 else 0)⟩
def Rule844 (state : Bool) (x : Charges) (v : RiderRules) :=
 let extended := state=false ∧ x.yearBegins≥2010
 let applies := x.product=.life ∨ x.product=.ordinaryAnnuity ∧ extended
 chargeAssumptions x ∧
  (¬ applies → v=⟨.outsideRule,0,0⟩) ∧
  (applies → v.scopeForAdditionalTermsOnly=(if state then .appliesToSection else .appliesToTitle) ∧
    (extended → v.increaseGuidelineLimitBy=0 ∧
                v.barredByThisSection213=(if x.qualifiedAdditionalCoverage then x.currentCharge else 0)) ∧
    (¬extended → v.increaseGuidelineLimitBy+x.thoseThatReducedPremiumsUnder7702f=x.chargesAgainstContractValueToDateExceptPremiums ∧
        v.barredByThisSection213+(if x.qualifiedAdditionalCoverage then x.currentChargeIncludedUnder72e10 else 0)=x.currentCharge))
theorem before_and_after (state : Bool) (x : Charges) (v : RiderRules) :
 termsOfRider state x=some v ↔ Rule844 state x v := by
 simp only [termsOfRider,only_added_terms,Rule844,afterChange]
 cases h:chargeAssumptions x
 · simp
 · simp only [chargeAssumptions,Bool.and_eq_true,decide_eq_true_eq] at h
   cases v;cases state <;>simp <;>grind
def extraRider (k : BaseProduct) : Charges :=
  ⟨k,⟨2018,4,1⟩,2025,true,true,10000,4000,1000,0⟩
end TaxLaw.DefinitionLaw
