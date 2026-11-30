import TaxLaw.TypesOfPoliticalFunds
import TaxLaw.EducationFunds
namespace TaxLaw.EntityIncomeLaw
open Lean
open TaxExempt (EducationContribution)

def regularDeposit (q : EducationContribution) :=
   if q.priorByThisDonor>q.priorAllDonors then none else some (TaxExempt.roomESA q)

theorem individual_and_shared_limits (x : EducationContribution) (n : Nat) :
   regularDeposit x=some n ↔ x.priorByThisDonor≤x.priorAllDonors ∧
   ((x.cash ∧ (¬x.afterAge18 ∨ x.specialNeeds) ∧
       n=min (TaxExempt.contributionCap x-x.priorByThisDonor) (2000-x.priorAllDonors)) ∨
    ((¬x.cash ∨ (x.afterAge18 ∧ ¬x.specialNeeds)) ∧ n=0)) := by
   simp [regularDeposit,TaxExempt.roomESA];grind

theorem nonindividual_ignores_income (x : EducationContribution) (s : x.nonIndividualContributor) :
  TaxExempt.contributionCap x=2000 := by
  simp [TaxExempt.contributionCap,s]

structure SchoolDraw where
   funds : Savings.Facts
   eligibleCosts : Nat
   taxFreeAssistance : Nat
   amountUsedFor25A : Nat
   expenseAllocatedTo529Instead : Nat
   deriving Repr,ToJson,FromJson
def availableSchoolCosts (z : SchoolDraw) :=
   z.eligibleCosts-z.taxFreeAssistance-z.amountUsedFor25A-z.expenseAllocatedTo529Instead

def educationDraw (ca : Bool) (z : SchoolDraw) :=
   if Savings.factsOk z.funds then some (Savings.charge ca z.funds (availableSchoolCosts z)) else none

theorem education_inclusion_and_increase (ca : Bool) (z : SchoolDraw) (v : Savings.Charge) :
   educationDraw ca z=some v ↔ Savings.factsOk z.funds ∧
     let amount := z.eligibleCosts-(z.taxFreeAssistance+z.amountUsedFor25A+z.expenseAllocatedTo529Instead)
     v.capitalReturned=z.funds.total-z.funds.earnings ∧
     v.qualifying=min amount z.funds.total ∧ v.exemptEarnings=Savings.taxFree z.funds amount ∧
     v.taxableEarnings=z.funds.earnings-v.exemptEarnings ∧
     v.subjectToIncrease=min v.taxableEarnings
       (z.funds.earnings-Savings.taxFree z.funds (amount+Savings.relief ca z.funds)) ∧
     v.additionalTax=Savings.rounded v.subjectToIncrease (if ca then 40 else 10) := by
   have cost : availableSchoolCosts z =
       z.eligibleCosts-(z.taxFreeAssistance+z.amountUsedFor25A+z.expenseAllocatedTo529Instead) := by
       unfold availableSchoolCosts;omega
   cases v; simp [educationDraw,Savings.charge, cost];grind

structure ChangedAccount where
   sameBeneficiary : Bool
   member529e2 : Bool
   ageOnRelevantDay : Nat
   specialNeeds : Bool
   elapsedDays : Nat
   earlierRolloverWithinTwelveMonths : Bool
   depositedInOtherCoverdell : Nat
   distributed : Nat
   deriving Repr,ToJson,FromJson

def properFamily (s : ChangedAccount) :=
    s.member529e2 && (s.ageOnRelevantDay<30 || s.specialNeeds)
def ordinaryTransfer (q : ChangedAccount) :=
    (q.sameBeneficiary || properFamily q) && q.elapsedDays≤60 && !q.earlierRolloverWithinTwelveMonths

def ESAtransfer (s : ChangedAccount) : Nat × Bool :=
    (if ordinaryTransfer s then min s.depositedInOtherCoverdell s.distributed else 0,properFamily s)

theorem rollover_or_change (q : ChangedAccount) (a : Nat × Bool) :
    some (ESAtransfer q)=some a ↔
    (a.2 ↔ q.member529e2 ∧ (q.ageOnRelevantDay<30 ∨ q.specialNeeds)) ∧
      a.1=(if (q.sameBeneficiary ∨ a.2) ∧ ¬q.earlierRolloverWithinTwelveMonths ∧ q.elapsedDays≤60
             then min q.distributed q.depositedInOtherCoverdell else 0) := by
    rcases a with ⟨v,b⟩
    simp [ESAtransfer,ordinaryTransfer,properFamily,Nat.min_comm];grind

structure AccountMaintenance where
   qualifyingCustody530g : Bool
   report530hRequired : Bool
   qualifyingStatusOfAccount : Bool
   deathOr30BalanceMustBeDistributedAfterAnyExceptions : Bool
   balanceAtEndOf30Days : Nat
   returnedContributionBeforeFirstDayMonthSix : Bool
   includesAssociatedNetIncome : Bool
   associatedNetIncome : Nat
   deriving Repr,ToJson,FromJson

structure AccountTerms where
   custodianIsTrustee : Bool
   concurrentCopyRequiredByFTB : Bool
   exemptExceptForUnrelatedTaxSubjectToApplicableDisqualifications : Bool
   deemedDistributed : Nat
   contributionReturnExemptFromIncrease : Bool
   attributableEarningsTaxedToContributorInContributionYear : Nat
   deriving Repr,ToJson,DecidableEq
def management (ca : Bool) (x : AccountMaintenance) : AccountTerms :=
    let correct := x.returnedContributionBeforeFirstDayMonthSix && x.includesAssociatedNetIncome
    ⟨x.qualifyingCustody530g,ca && x.report530hRequired,x.qualifyingStatusOfAccount,
      if x.deathOr30BalanceMustBeDistributedAfterAnyExceptions then x.balanceAtEndOf30Days else 0,
      correct,if correct then x.associatedNetIncome else 0⟩

theorem administering_esa (ca : Bool) (x : AccountMaintenance) (v : AccountTerms) :
    some (management ca x)=some v ↔
      v.custodianIsTrustee=x.qualifyingCustody530g ∧
      (v.concurrentCopyRequiredByFTB ↔ ca ∧ x.report530hRequired) ∧
      v.exemptExceptForUnrelatedTaxSubjectToApplicableDisqualifications=x.qualifyingStatusOfAccount ∧
      v.deemedDistributed=(if x.deathOr30BalanceMustBeDistributedAfterAnyExceptions
                             then x.balanceAtEndOf30Days else 0) ∧
      (v.contributionReturnExemptFromIncrease ↔ x.returnedContributionBeforeFirstDayMonthSix ∧
          x.includesAssociatedNetIncome) ∧
      v.attributableEarningsTaxedToContributorInContributionYear=(if v.contributionReturnExemptFromIncrease
             then x.associatedNetIncome else 0) := by
    cases v; simp [management];grind

def afterOtherPlans (relief : Bool) : SchoolDraw :=
   ⟨(TaxExempt.collegeBill relief).annual,14600,5000,400,2200⟩
end TaxLaw.EntityIncomeLaw
