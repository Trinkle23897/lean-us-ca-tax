import TaxLaw.GrowthElection
namespace TaxLaw.ProtectedLaw
open Lean
open Redress
deriving instance Repr,ToJson,FromJson for EmployerPlan,Redress.Class,General
-- Paragraphs 2, 3, 6, 7, 8 of §129(d). Do not import the
-- dependent-care expense test or the concentration test (4).
def plan128 (p : JointCondition.Program) :=
 p.separateWrittenEmployerExclusiveServicePlan && p.noticeAndTermsToEligible &&
 p.writtenAnnualAmountsFurnishedByJanuary31OrAdjustedDeadline && p.contributionsNotDiscriminatoryApartFromUse &&
 p.secretaryApprovedClassificationIgnoringExcludedEmployeesAndUse &&
 55*(JointCondition.comparison p).2 ≤ 100*(JointCondition.comparison p).1
theorem five_tests (p : JointCondition.Program) (v : Bool) :
 some (plan128 p)=some v ↔ (v ↔ p.separateWrittenEmployerExclusiveServicePlan ∧
 p.noticeAndTermsToEligible ∧ p.writtenAnnualAmountsFurnishedByJanuary31OrAdjustedDeadline ∧
 p.contributionsNotDiscriminatoryApartFromUse ∧ p.secretaryApprovedClassificationIgnoringExcludedEmployeesAndUse ∧
 100*(JointCondition.comparison p).1 ≥ 55*(JointCondition.comparison p).2) := by
 simp [plan128,ExclusionLaw.sameAnswer v];grind
-- Index numerator/denominator measures the nonnegative §1(f)(3)
-- increase relative to 2026 for the tax year in question.
def accountLimit (x : EmployerPlan) :=
 5000 + if x.year<2028 then 0 else 100*(50*x.indexingNumerator/x.indexingDenominator)
def bothAccounts (x : EmployerPlan × Nat) :=
 if sponsored x.1 && x.2+x.1.payment≤accountLimit x.1 then
 some (employerAmount x.1,accountLimit x.1-x.2-x.1.payment) else none
theorem two_ceilings (x : EmployerPlan × Nat) (v : Nat × Nat) :
 bothAccounts x=some v ↔ let p:=x.1
 p.date.valid ∧ p.date.stamp≥20260704 ∧ p.year≥2026 ∧ p.year=p.date.year ∧
 p.writtenEmployeeOnlyMeets129Tests ∧ p.admissibleForEmployeeOrDependent ∧
 (p.year≥2028 → p.indexingDenominator>0) ∧ p.previouslyExcluded≤limit p ∧
 v.1+p.previouslyExcluded=min (p.payment+p.previouslyExcluded) (limit p) ∧
 v.2+x.2+p.payment=accountLimit p := by
 simp [bothAccounts,sponsored,opened,employerAmount];grind
theorem round_increase_only (x : EmployerPlan) :
 (limit x)%100=0 ∧ (accountLimit x)%100=0 := by
 unfold limit accountLimit;split <;> omega
def employerDeposit (day : Nat) : EmployerPlan × Nat :=
 (⟨2026,⟨2026,7,day⟩,true,true,1900,700,0,1⟩,4300)

inductive Contributor
 | government170c1 (possessionOrPoliticalSubdivisionThereof : Bool)
 | indianTribalGovernment | exempt501c3 | other
 deriving DecidableEq,Repr,ToJson,FromJson
def fundingSource : Contributor → Bool
 | .government170c1 e => !e
 | .indianTribalGovernment | .exempt501c3 => true
 | .other => false
def proRataGeneral (x : Contributor × General) :=
 if fundingSource x.1 && Redress.general x.2 then some x.2.paymentCents else none
def SufficientClass : Redress.Class → Prop
 | .designatedArea n => n≥5000
 | _ => True
theorem general_funding (x : Contributor × General) (v : Nat) :
 proRataGeneral x=some v ↔ let p:=x.2
 (x.1=.government170c1 false ∨ x.1=.indianTribalGovernment ∨ x.1=.exempt501c3) ∧
 p.matchingAccountUnder18AtYearEnd ∧ p.secretaryFromEligibleFunder ∧
 p.year≥2026 ∧ p.date.valid ∧ p.date.year=p.year ∧ p.date.stamp≥20260704 ∧ SufficientClass p.group ∧
 p.count>0 ∧ p.count*v=p.fundingCents ∧ v=p.paymentCents := by
 have hc (c : Redress.Class) : specific c=true ↔ SufficientClass c := by
    cases c <;> simp [specific,SufficientClass]
 rcases x with ⟨f,g⟩
 cases f <;> simp [proRataGeneral,Redress.general,fundingSource,opened,hc] <;> grind (splits:=18)
def district (n : Nat) : Contributor × General :=
 (.indianTribalGovernment,⟨2026,⟨2026,7,5⟩,true,true,.designatedArea n,n,n*2500,2500⟩)
end TaxLaw.ProtectedLaw
