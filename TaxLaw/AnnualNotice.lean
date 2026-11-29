import TaxLaw.BeneficialRecords
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
def yearLetter (f : Nat → Bool) :=
  direct (fun q : Nat × Nat => f q.2) (fun q => january q.1)
def boats : Article "US:6050A" := ⟨yearLetter (fun crewWithin3121b20 => crewWithin3121b20>0)⟩
def boatsCA : Article "CA:18644" := ⟨yearLetter (fun crewWithin13009o => crewWithin13009o>0)⟩
def unemployment : Article "US:6050B" := ⟨yearLetter (fun annualComp => annualComp≥10)⟩
def energyPrograms : Article "US:6050D" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2) (fun (_administersCoveredProgram,_regulatoryDuty) =>
    "Provide prescribed information about grants or subsidized energy financing.")⟩
def localRefund (annualRefundOffsetOrCredit : Nat) (determinedNoItemized : Bool) :=
  (decide (annualRefundOffsetOrCredit≥10),annualRefundOffsetOrCredit≥10 && !determinedNoItemized)
def statementsOfRefund : Article "US:6050E" :=
  ⟨onFacts (fun q : Nat × Bool => localRefund q.1 q.2)⟩
theorem refund_without_statement (n : Nat) (h : 10≤n) :
    localRefund n true = (true,false) := by simp [localRefund,h]
def social : Article "US:6050F" :=
  ⟨onFacts (fun q : Nat × List Nat × List Nat × List Nat =>
    let (year,paid,repaid,reduced224orRail) := q
    (january year,paid.sum,repaid.sum,reduced224orRail.sum))⟩
def rail : Article "US:6050G" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat => let (year,paid,tierOne,contributions72r) := q
    (january year,paid-tierOne,contributions72r))⟩
structure SecuredLoan where
  coveredLoanInBusiness : Bool
  acquiredInterestInSatisfaction : Bool
  reasonToKnowAbandonment : Bool
  loanToIndividualSecuredByTangiblePersonal : Bool
  useInvestmentOrBusiness : Bool
def reportLoan (x : SecuredLoan) :=
  x.coveredLoanInBusiness && (x.acquiredInterestInSatisfaction || x.reasonToKnowAbandonment) &&
    (!x.loanToIndividualSecuredByTangiblePersonal || x.useInvestmentOrBusiness)
def disposal : Article "US:6050J" := ⟨onFacts reportLoan⟩
def transfers : Article "US:6050K" := ⟨onFacts (fun q : Bool × Bool × Bool =>
  let (exchange751a,notified,regulatoryException) := q
  (exchange751a,exchange751a && notified && !regulatoryException))⟩
structure Agency where
  principalContract : Bool
  licenseOrSubcontractAdministrativelyIncluded : Bool
  value : Nat
  classMinimum : Nat
def contract (x : Agency) :=
  (x.principalContract || x.licenseOrSubcontractAdministrativelyIncluded) && x.value≥x.classMinimum
def federalHead : Article "US:6050M" := ⟨onFacts contract⟩
def stateHead : Article "CA:18646" := ⟨onFacts contract⟩
def originalIssueCopy : Article "CA:18649" :=
  ⟨direct (fun q : Bool × Bool => q.1 && q.2) (fun (_issuerUnderPart,_provided1275c2) => "Copy to FTB.")⟩
def careLetter : Article "US:6050Q" := ⟨yearLetter (fun ltcBenefitsPaid => ltcBenefitsPaid>0)⟩
def tradeFish : Article "US:6050R" := ⟨yearLetter (fun annualCashToCommercialCatcherForResale => annualCashToCommercialCatcherForResale≥600)⟩
def tuition : Article "US:6050S" := ⟨onFacts (fun q : Bool × Bool × Nat × Bool =>
  let (eligibleEnrollment,coveredReimbursements,qualifiedLoanInterest,exceptedByRegulation) := q
  !exceptedByRegulation && (eligibleEnrollment || coveredReimbursements || qualifiedLoanInterest≥600))⟩
def advancedCredit : Article "US:6050T" :=
  ⟨yearLetter (fun eligibleMonths7527 => eligibleMonths7527>0)⟩
def chargePolicy : Article "US:6050U" := ⟨yearLetter (fun excludedCharges72e11 => excludedCharges72e11>0)⟩
def charities : Article "US:6050V" := ⟨onFacts (fun q : Bool × Bool × Bool =>
  let (applicableExempt,acquiresInterestInApplicablePolicy,structuredPool) := q
  applicableExempt && acquiresInterestInApplicablePolicy && structuredPool)⟩
end TaxLaw.ReturnsData
