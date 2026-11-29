import TaxLaw.EmployeeDiscountElections
import TaxLaw.Multiemployer
namespace TaxLaw.RetirementLaw
open Lean
open EmployeePlan (FundType)
/-- §412(e)(3). Benefits are measured at normal retirement,
    guaranteed to the extent premiums were paid. -/
structure InsurancePlan where
  exclusivelyIndividualContracts : Bool
  timelyLevelAnnualPremiums : Bool
  equalBenefitsGuaranteedByLicensedCarrier : Bool
  allPremiumsPaidBeforeLapseOrReinstated : Bool
  rightsEverPledgedThisYear : Bool
  anyPolicyLoanDuringYear : Bool
  equivalentExclusiveGroupAsDetermined : Bool
  deriving Repr, ToJson, FromJson

def insuredOnly (q : InsurancePlan) :=
  q.equivalentExclusiveGroupAsDetermined || (q.exclusivelyIndividualContracts && q.timelyLevelAnnualPremiums &&
   q.equalBenefitsGuaranteedByLicensedCarrier && q.allPremiumsPaidBeforeLapseOrReinstated &&
   !q.rightsEverPledgedThisYear && !q.anyPolicyLoanDuringYear)

theorem group_or_six_requirements (q : InsurancePlan) (v : Bool) :
    some (insuredOnly q)=some v ↔
      (v=false ↔ ¬q.equivalentExclusiveGroupAsDetermined ∧
       (¬q.exclusivelyIndividualContracts ∨ ¬q.timelyLevelAnnualPremiums ∨
        ¬q.equalBenefitsGuaranteedByLicensedCarrier ∨ ¬q.allPremiumsPaidBeforeLapseOrReinstated ∨
         q.rightsEverPledgedThisYear ∨ q.anyPolicyLoanDuringYear)) := by
  cases v <;> simp [insuredOnly] <;> grind

structure FundingPlan where
  qualifiesOrDetermined401a403aSinceEffectiveYear : Bool
  profitSharingOrStockBonus : Bool
  insurance : InsurancePlan
  public414d : Bool
  churchWithout410dElection : Bool
  employerContributionsProvidedAfterSep21974 : Bool
  under501c8Or9WithoutEmployerContributions : Bool
  lastPlanYearOfCoveredMultiTermination : Option Nat
  criticalMultiRehabAdoptedAndCompliant : Bool
  controlledGroupBCMO : Bool
  deriving Repr, ToJson, FromJson

inductive Responsible where
  | outsideFunding | rehabException | employer | jointAndSeveral
  deriving DecidableEq, Repr, ToJson

def original401 (q : FundingPlan) :=
  q.public414d || q.churchWithout410dElection || q.under501c8Or9WithoutEmployerContributions

def applies412 (q : FundingPlan) :=
  q.qualifiesOrDetermined401a403aSinceEffectiveYear && q.lastPlanYearOfCoveredMultiTermination.all (2025 ≤ ·) &&
    !q.profitSharingOrStockBonus && !insuredOnly q.insurance && !original401 q &&
    q.employerContributionsProvidedAfterSep21974

def owesAndHistoricalTest (q : FundingPlan) : Responsible × Bool :=
  let duty := if !applies412 q then Responsible.outsideFunding
    else if q.criticalMultiRehabAdoptedAndCompliant then .rehabException
    else if q.controlledGroupBCMO then .jointAndSeveral else .employer
  (duty,original401 q)

def Scope412 (q : FundingPlan) :=
  q.qualifiesOrDetermined401a403aSinceEffectiveYear ∧
  (∀ y, q.lastPlanYearOfCoveredMultiTermination=some y → 2025 ≤ y) ∧
  ¬q.profitSharingOrStockBonus ∧ ¬insuredOnly q.insurance ∧
  ¬original401 q ∧ q.employerContributionsProvidedAfterSep21974

def FundingLiability (q : FundingPlan) (v : Responsible × Bool) :=
  (v.2 ↔ q.public414d ∨ q.churchWithout410dElection ∨ q.under501c8Or9WithoutEmployerContributions) ∧
   ((¬Scope412 q ∧ v.1=.outsideFunding) ∨
    (Scope412 q ∧ q.criticalMultiRehabAdoptedAndCompliant ∧ v.1=.rehabException) ∨
    (Scope412 q ∧ ¬q.criticalMultiRehabAdoptedAndCompliant ∧
       ((q.controlledGroupBCMO ∧ v.1=.jointAndSeveral) ∨ (¬q.controlledGroupBCMO ∧ v.1=.employer))))

theorem applies_through_termination (x : FundingPlan) (v : Responsible × Bool) :
    some (owesAndHistoricalTest x) = some v ↔ FundingLiability x v := by
  have sc : applies412 x ↔ Scope412 x := by
    cases d:x.lastPlanYearOfCoveredMultiTermination <;> simp [Scope412,applies412,d,and_assoc]
  have hist : original401 x ↔ x.public414d ∨ x.churchWithout410dElection ∨
                              x.under501c8Or9WithoutEmployerContributions := by simp [original401,or_assoc]
  cases v; simp [FundingLiability,owesAndHistoricalTest,←sc,←hist];grind

def oldGroup (year : Nat) : FundingPlan :=
  ⟨true,false,⟨false,false,false,false,false,false,false⟩,false,false,true,false,some year,false,true⟩
end TaxLaw.RetirementLaw
