import TaxLaw.ContributionParity
import TaxLaw.EducationFunds
namespace TaxLaw.ExclusionLaw
open Lean
-- §§529(a),(b) and (e). Verified HEA §481 at the referenced
-- vintage AND Title IV eligibility, all participating schools.
inductive TuitionIssuer where
 | stateOrAgency
 | schools (eligibleAndTitleIV : Bool)
 | other
 deriving Repr,ToJson,FromJson,DecidableEq

structure Plan529 where
 issuer : TuitionIssuer
 creditsOrCertificatesForQualifiedTuition : Bool
 individualExpenseSavingsAccount : Bool
 cashOnly : Bool
 separateAccountingPerBeneficiary : Bool
 maximumInvestmentDirectionsPerCalendarYear : Nat
 noSecurityForLoan : Bool
 safeguardsAgainstExcessContributions : Bool
 usExclusiveTrust408a2and5AndDeterminationOrRegulatoryException : Bool
 deriving Repr,ToJson,FromJson
def recognizedPlan (p : Plan529) :=
 let issuer:=match p.issuer with
 | .stateOrAgency => p.creditsOrCertificatesForQualifiedTuition || p.individualExpenseSavingsAccount
 | .schools ok => ok && p.creditsOrCertificatesForQualifiedTuition &&
              p.usExclusiveTrust408a2and5AndDeterminationOrRegulatoryException
 | _ => false
 issuer && p.cashOnly && p.separateAccountingPerBeneficiary &&
 p.maximumInvestmentDirectionsPerCalendarYear≤2 && p.noSecurityForLoan && p.safeguardsAgainstExcessContributions
def Qualifies529 (x : Plan529) : Prop :=
 x.cashOnly ∧ x.separateAccountingPerBeneficiary ∧ x.maximumInvestmentDirectionsPerCalendarYear≤2 ∧
 x.noSecurityForLoan ∧ x.safeguardsAgainstExcessContributions ∧
 ((x.issuer=.stateOrAgency ∧ (x.individualExpenseSavingsAccount ∨ x.creditsOrCertificatesForQualifiedTuition)) ∨
  (x.issuer=.schools true ∧ x.creditsOrCertificatesForQualifiedTuition ∧
              x.usExclusiveTrust408a2and5AndDeterminationOrRegulatoryException))
theorem offered_plan (x : Plan529) : recognizedPlan x ↔ Qualifies529 x := by
 cases t : x.issuer <;> simp [recognizedPlan,Qualifies529,t] <;> grind

inductive ExemptProgram
 | federalExcept511Not514debt
 | caPITandCorporationsExcept23731
 deriving Repr,ToJson,DecidableEq
def planTax (ca : Bool) (p : Plan529) : Option ExemptProgram :=
 if recognizedPlan p then some (if ca then .caPITandCorporationsExcept23731 else .federalExcept511Not514debt)
 else none
theorem program_itself (ca : Bool) (p : Plan529) (v : ExemptProgram) :
 planTax ca p=some v ↔ Qualifies529 p ∧ (v=.caPITandCorporationsExcept23731 ↔ ca) := by
 cases ca <;> cases v <;> simp [planTax,offered_plan]
def stateEducation : Plan529 := ⟨.stateOrAgency,false,true,true,true,2,true,true,false⟩

-- Reporting by the responsible officer, employee or designee.
structure PlanReporting where
 madeAsRequiredToSecretaryAndBeneficiaries : Bool
 rothDistribution : Bool
 trusteeReportIncludingContributionsDistributionsAndEarningsAsOfDate : Bool
 simultaneousCopyAsRequiredToFTB : Bool
 deriving Repr,ToJson,FromJson
def planReport (ca : Bool) (p : PlanReporting) :=
 p.madeAsRequiredToSecretaryAndBeneficiaries &&
 (!p.rothDistribution || p.trusteeReportIncludingContributionsDistributionsAndEarningsAsOfDate) &&
 (!ca || p.simultaneousCopyAsRequiredToFTB)
theorem program_reports (ca : Bool) (x : PlanReporting) (v : Bool) :
 some (planReport ca x)=some v ↔ (v=true ↔
 x.madeAsRequiredToSecretaryAndBeneficiaries ∧
 (ca → x.simultaneousCopyAsRequiredToFTB) ∧
 (x.rothDistribution → x.trusteeReportIncludingContributionsDistributionsAndEarningsAsOfDate)) := by
 simp [planReport,sameAnswer v];grind

inductive UseOf529
 | ordinaryBeneficiary
 | changedBeneficiary
 | governmentOrExemptCharityScholarshipRecipient
 | contributorForBeneficiary
 | neither
 deriving Repr,ToJson,FromJson,DecidableEq
def deferredBy529 (r : UseOf529) := (r != .neither && r != .contributorForBeneficiary,r != .neither)
theorem no_income_merely_in_plan (r : UseOf529) (v : Bool × Bool) :
 some (deferredBy529 r)=some v ↔
 (v.1=true ↔ r∈[.ordinaryBeneficiary,.changedBeneficiary,.governmentOrExemptCharityScholarshipRecipient]) ∧
 (v.2=true ↔ v.1 ∨ r=.contributorForBeneficiary) := by
 cases r <;> cases v <;> simp [deferredBy529] <;> grind
end TaxLaw.ExclusionLaw
