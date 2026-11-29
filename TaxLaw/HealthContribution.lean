import TaxLaw.BenefitsReports
import TaxLaw.EmployerHealthPlan
import TaxLaw.ComparableAccounts
namespace TaxLaw.ExclusionLaw
open Lean
open HealthPay
deriving instance Repr,ToJson,FromJson for Arrangement,Premium
deriving instance DecidableEq,Repr,ToJson for ExemptPremium
def paidForHealth (p : Premium) :=
 if p.coveredEmployee then some (coverageEffect p) else none
def employerCoverage (p : Premium) (v : ExemptPremium) : Prop :=
 p.coveredEmployee ∧ (v.reportTotalDeductOnlyWhenPaidNo4980B ↔ v.comparabilityPenaltyCheck.isSome) ∧
 (match p.coverage with
 | .medical => v.comparabilityPenaltyCheck=none ∧ v.excluded=p.employerAmount
 | .qualifiedLongTermCareThroughFSA | .qsehraWithoutMEC =>
   v.comparabilityPenaltyCheck=none ∧ v.excluded=0
 | .archer e room => v.comparabilityPenaltyCheck=some "4980E" ∧
       v.excluded=min p.employerAmount (if e then room else 0)
 | .hsa e room => v.comparabilityPenaltyCheck=some "4980G" ∧
       v.excluded=min p.employerAmount (if e then room else 0))
theorem exclusions106 (x : Premium) (v : ExemptPremium) :
 paidForHealth x=some v ↔ employerCoverage x v := by
 cases v;cases h : x.coverage <;> simp [employerCoverage,paidForHealth,coverageEffect,h] <;> grind

structure HealthInput where
 insured : Bool
 underlyingCoverage : Nat
 statedCoverage : Nat
 value : Nat
 benefitPlanReimbursesSpecifiedExpenses : Bool
 condition7702BAndCoverageHere : Bool
 menstrual223d2D : Bool
 qsehra9831dPaysMedical213d : Bool
 minimumCoverageInCareMonth5000A : Bool
 deriving Repr,ToJson,FromJson
def healthTreatments (x : HealthInput) :=
 let maximum:=if x.insured then x.underlyingCoverage else x.statedCoverage
 (x.condition7702BAndCoverageHere && x.benefitPlanReimbursesSpecifiedExpenses && maximum<5*x.value,
   x.menstrual223d2D, x.qsehra9831dPaysMedical213d && !x.minimumCoverageInCareMonth5000A)
theorem separately_105_106 (x : HealthInput) (v : Bool × Bool × Bool) :
 some (healthTreatments x)=some v ↔
 (v.1=true ↔ x.benefitPlanReimbursesSpecifiedExpenses ∧ x.condition7702BAndCoverageHere ∧
   (if x.insured then x.underlyingCoverage else x.statedCoverage)<5*x.value) ∧
 (v.2.1=true ↔ x.menstrual223d2D) ∧
 (v.2.2=true ↔ x.qsehra9831dPaysMedical213d ∧ ¬x.minimumCoverageInCareMonth5000A) := by
 rcases v with ⟨a,b,c⟩
 simp [healthTreatments,sameAnswer a,sameAnswer b,sameAnswer c]; grind

-- With respect to HSA / Archer contributions: the choice alone
-- adds zero to income. Deduct only when paid and independently
-- deductible. Report the employee AND spouse's employer funding.
structure AccountContribution where
 required6012 : Bool
 allEmployersForEmployee : Nat
 allEmployersForSpouse : Nat
 taxpayerEmployerOtherwiseDeductible : Nat
 yearPaidAmount : Nat
 deriving Repr,ToJson,FromJson
def employerFiling (x : AccountContribution) : Nat × Nat × Option Nat :=
 (0,min x.yearPaidAmount x.taxpayerEmployerOtherwiseDeductible,
    if x.required6012 then some (x.allEmployersForEmployee+x.allEmployersForSpouse) else none)
theorem total_both_accounts (x : AccountContribution) (v : Nat × Nat × Option Nat) :
 some (employerFiling x)=some v ↔
 v.1=0 ∧ v.2.1=min x.taxpayerEmployerOtherwiseDeductible x.yearPaidAmount ∧
 (if x.required6012 then v.2.2=some (x.allEmployersForEmployee+x.allEmployersForSpouse)
                       else v.2.2=none) := by
 rcases v with ⟨n,m,p⟩; cases h : x.required6012 <;> simp [employerFiling,h,Nat.min_comm,eq_comm]

def fivefold (x : Nat) : HealthInput :=
 ⟨true,x,9999,100,true,true,true,true,false⟩
end TaxLaw.ExclusionLaw
