import TaxLaw.DistributionsBeforeEighteen
namespace TaxLaw.ProtectedLaw
open Lean
-- Calendar years. After age 17 ordinary rules under §408(a)
-- are the default except for specific statutory modifications.
inductive Item530
 | traditional408aExceptModifications | sep408kOrSimple408p
 | distributions408dOrReports408i | subjectTo219IncludingPriorYear219f3
 | countsTowardOtherPlans | separate408d2Pool | substitute530Ab1In408h
 | secretaryMustConsiderComplianceReliabilityServiceAndCosts
 | annualAndRolloverReportsRequired530Ai
 deriving Repr,ToJson,FromJson
def trait (ca growth : Bool) : Item530 → Bool
 | .traditional408aExceptModifications | .separate408d2Pool | .substitute530Ab1In408h => true
 | .sep408kOrSimple408p => false
 | .distributions408dOrReports408i | .subjectTo219IncludingPriorYear219f3 | .countsTowardOtherPlans => !growth
 | .secretaryMustConsiderComplianceReliabilityServiceAndCosts => !ca
 | .annualAndRolloverReportsRequired530Ai => growth
def relation408 (ca : Bool) (q : Nat × Nat × Item530) :=
 if q.1<2026 then none else some (trait ca (q.2.1<18) q.2.2)
theorem ira_exceptions (ca : Bool) (q : Nat × Nat × Item530) (v : Bool) :
 relation408 ca q=some v ↔ q.1≥2026 ∧
 match q.2.2 with
 | .traditional408aExceptModifications | .separate408d2Pool | .substitute530Ab1In408h => v=true
 | .sep408kOrSimple408p => v=false
 | .distributions408dOrReports408i | .subjectTo219IncludingPriorYear219f3 | .countsTowardOtherPlans => (v ↔ q.2.1≥18)
 | .secretaryMustConsiderComplianceReliabilityServiceAndCosts => (v ↔ ¬ca)
 | .annualAndRolloverReportsRequired530Ai => (v ↔ q.2.1≤17) := by
 rcases q with ⟨y,a,k⟩
 cases k <;> cases v <;> simp [relation408,trait] <;> grind

structure TrusteeReport where
 year : Nat
 ageAttainedDuringYear : Nat
 contributorSecretaryAccountHolderParentOrLegalGuardian : Bool
 paymentCents : Nat
 dayOfQualifiedRolloverReceived? : Option Nat
 deriving Repr,ToJson,FromJson
structure InformationDue where
 toSecretaryAndBeneficiaryContributionsDistributionsCurrentValueBasisAndRequiredInfo : Bool
 specifyAmountAndSource : Bool
 receivingTrusteeToSecretaryBeneficiaryDetailsTrusteeAccountAndRoutingDetailsPlusRequiredInfoDueOrdinal? : Option Nat
 copyToFTBAsFederal : Bool
 deriving DecidableEq,Repr,ToJson
def trusteeNotice (ca : Bool) (x : TrusteeReport) : Option InformationDue :=
 if x.year≥2026 && x.ageAttainedDuringYear<18 then
 some ⟨true,x.paymentCents>2500 && !x.contributorSecretaryAccountHolderParentOrLegalGuardian,
 x.dayOfQualifiedRolloverReceived?.map (·+30),ca⟩ else none
theorem required_copies (ca : Bool) (x : TrusteeReport) (v : InformationDue) :
 trusteeNotice ca x=some v ↔ x.year≥2026 ∧ x.ageAttainedDuringYear≤17 ∧
 v.toSecretaryAndBeneficiaryContributionsDistributionsCurrentValueBasisAndRequiredInfo ∧
 (v.specifyAmountAndSource ↔ x.paymentCents>25*100 ∧ ¬x.contributorSecretaryAccountHolderParentOrLegalGuardian) ∧
 v.receivingTrusteeToSecretaryBeneficiaryDetailsTrusteeAccountAndRoutingDetailsPlusRequiredInfoDueOrdinal?=
     x.dayOfQualifiedRolloverReceived?.map (·+30) ∧ v.copyToFTBAsFederal=ca := by
 cases v;simp [trusteeNotice];grind
def transitions (ca : Bool) (q : Nat × Nat × YoungExit) :=
 if q.1>2025 then before18 ca q.2 else none
theorem applicable_at_exit (ca : Bool) (q : Nat × Nat × YoungExit) (v : Deemed) :
 transitions ca q=some v ↔ q.1≥2026 ∧ SpecialExit ca q.2 v := by
 rw [←whole_or_direct]
 simp [transitions];grind
end TaxLaw.ProtectedLaw
