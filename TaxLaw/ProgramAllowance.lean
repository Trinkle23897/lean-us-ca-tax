import TaxLaw.CertificateAmounts
namespace TaxLaw.FinancingLaw
open Lean
open PersonalCredit
-- Authority is measured in bond dollars, the credit pool in
-- ten-thousandths of a dollar. Do not round the products per loan.
structure CappedProgram where
 bondDollarsNotIssued : Nat
 certifiedAmountsAndRatesBps : List (Nat × Nat)
 meetsVolumeProcedures : Bool
 conformingCertificationProgram : Bool
 reasonableCauseWaiver : Bool
 yearOfCorrectionDetermination : Nat
 causingHomeRuleCity? : Option String
 deriving Repr,ToJson,FromJson
def weightedCertificates (x : CappedProgram) :=
 (x.certifiedAmountsAndRatesBps.map (fun p=>p.1*p.2)).sum
def excessCredit (x : CappedProgram) := weightedCertificates x-2500*x.bondDollarsNotIssued
-- Only the automatic §25(f)(1) cure. A waiver or alternate
-- certification program requires separate review of its terms.
inductive Reallocation where
 | withinCeiling
 | noAutomaticCure
 | reduce (year : Nat) (homeRuleCity? : Option String)
     (correctionUSDtimes10000 capLostUSDtimes10000 : Nat)
 deriving DecidableEq,Repr,ToJson
def relief25 (x : CappedProgram) : Reallocation :=
 if excessCredit x=0 then .withinCeiling
 else if !x.meetsVolumeProcedures || x.conformingCertificationProgram || x.reasonableCauseWaiver then .noAutomaticCure
 else .reduce (x.yearOfCorrectionDetermination+1) x.causingHomeRuleCity? (4*excessCredit x) (5*excessCredit x)
theorem smaller_future_ceiling (x : CappedProgram) (v : Reallocation) :
 some (relief25 x)=some v ↔
 (v=.withinCeiling ↔ weightedCertificates x≤2500*x.bondDollarsNotIssued) ∧
 (weightedCertificates x>2500*x.bondDollarsNotIssued →
  ((v=.noAutomaticCure ↔ ¬x.meetsVolumeProcedures ∨ x.conformingCertificationProgram ∨ x.reasonableCauseWaiver) ∧
   (v≠.noAutomaticCure → v=.reduce (x.yearOfCorrectionDetermination+1) x.causingHomeRuleCity?
     (4*excessCredit x) (5*excessCredit x)))) := by
 simp [relief25,excessCredit];grind
def programCap (nonissued : Nat) : CappedProgram :=
 ⟨nonissued,[(600000,2000),(1000000,1300)],true,false,false,2025,none⟩

structure Allocated where
 weightedFirstOrExcepted : Nat
 weightedTotal : Nat
 weightedTarget : Nat
 weightedIncomeException : Nat
 approvedPlan : Bool
 deriving Repr,ToJson,FromJson
def programShares (x : Allocated) : Bool :=
 Issue.percentAtLeast (if x.approvedPlan then 95 else 100) x.weightedFirstOrExcepted x.weightedTotal &&
 x.weightedTarget≤x.weightedTotal && 3*x.weightedIncomeException≤x.weightedTarget
theorem ceiling_on_prior_owners (x : Allocated) (v : Bool) :
 some (programShares x)=some v ↔ (v ↔
 x.weightedTotal>0 ∧ x.weightedTarget≤x.weightedTotal ∧ x.weightedFirstOrExcepted≤x.weightedTotal ∧
 x.weightedIncomeException≤x.weightedTarget/3 ∧
 (x.weightedFirstOrExcepted=x.weightedTotal ∨ (x.approvedPlan ∧
   20*(x.weightedTotal-x.weightedFirstOrExcepted)≤x.weightedTotal))) := by
 cases k:x.approvedPlan <;> simp [programShares,k,Issue.percentAtLeast,ExclusionLaw.sameAnswer v] <;>grind

structure CertificatePlan where
 eligibleStateOrPoliticalIssuer : Bool
 electionToForegoCapacity : Bool
 modifiedTests143AfterCures : Bool
 excludesMortgageAndVeteransBondFinancing : Bool
 lenderAndTransferRestrictionsAsRegulated : Bool
 developmentBlock : Bool
 requiresDeveloperPriceAssuranceToBoth : Bool
 daysFromRequiredNoticeToIssuance : Nat
 deriving Repr,ToJson,FromJson
def announcedPlan (x : CertificatePlan) :=
 x.eligibleStateOrPoliticalIssuer && x.electionToForegoCapacity && x.modifiedTests143AfterCures &&
 x.excludesMortgageAndVeteransBondFinancing && x.lenderAndTransferRestrictionsAsRegulated &&
 (!x.developmentBlock || x.requiresDeveloperPriceAssuranceToBoth) && x.daysFromRequiredNoticeToIssuance≥90
theorem developer_and_notice (x : CertificatePlan) (v : Bool) :
 some (announcedPlan x)=some v ↔ (v ↔ x.eligibleStateOrPoliticalIssuer ∧ x.electionToForegoCapacity ∧
 x.modifiedTests143AfterCures ∧ x.excludesMortgageAndVeteransBondFinancing ∧
 x.lenderAndTransferRestrictionsAsRegulated ∧ x.daysFromRequiredNoticeToIssuance≥90 ∧
 (x.developmentBlock → x.requiresDeveloperPriceAssuranceToBoth)) := by
 simp [announcedPlan,ExclusionLaw.sameAnswer v];grind

structure Borrower where
 correctlySpecifiedIssuedDebtAndResidenceUse : Bool
 borrowerTestsMet : Bool
 permissiblePenaltyOfPerjuryCertification : Bool
 electionYear : Nat
 incurredYear : Nat
 interestInIssueToEarlierRevocationOrDeparturePeriod : Bool
 creditorRelated : Bool
 deriving Repr,ToJson,FromJson
def usable (x : Borrower) :=
 x.correctlySpecifiedIssuedDebtAndResidenceUse && (x.borrowerTestsMet || x.permissiblePenaltyOfPerjuryCertification)
 && x.incurredYear≤x.electionYear+2 && x.interestInIssueToEarlierRevocationOrDeparturePeriod && !x.creditorRelated
theorem actual_or_certified (x : Borrower) (v : Bool) :
 some (usable x)=some v ↔ (v ↔
 x.correctlySpecifiedIssuedDebtAndResidenceUse ∧ (¬x.borrowerTestsMet → x.permissiblePenaltyOfPerjuryCertification) ∧
 x.incurredYear≤x.electionYear+2 ∧ x.interestInIssueToEarlierRevocationOrDeparturePeriod ∧ ¬x.creditorRelated) := by
 simp [usable,ExclusionLaw.sameAnswer v];grind
def manufactured (x : Nat × Nat × Bool) :=
 x.1≥400 && x.2.1>102 && x.2.2
theorem inclusion_only_for_25 (x : Nat × Nat × Bool) (v : Bool) :
 some (manufactured x)=some v ↔ (v ↔ 400≤x.1 ∧ 102<x.2.1 ∧ x.2.2) := by
 simp [manufactured,and_assoc,ExclusionLaw.sameAnswer v]
end TaxLaw.FinancingLaw
