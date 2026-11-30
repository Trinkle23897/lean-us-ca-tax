import TaxLaw.CorporationExpenseBranches
namespace TaxLaw.CompanyGroupLaw
open Lean
/-- For gas producers, distinguish qualification on allocation
    from certification. A late notification fails the test even
    when the earlier allocation was timely. -/
def postedRefund (g : Bool) (s : Store) :=
    if refundAllowed g s then s.refundPaidOrAccrued else 0

def branchesClub : LocalCases.Branches (Overhead.Organization) (Option (Nat × Nat × String)) where
   subject := fun x => x.memberServicesPrimaryAndTaxable
   overrideRule := fun x => x.subjectToSubchapterHOrL || x.special456BeforeOctober91969OrAffiliate || x.fullYearExchangeOrMarket || x.primaryNewsGatheringAndDistributionToMembers
   elsewhere := fun _ => some (none)
   normal := fun x => some (some (Overhead.organization x))
   exceptional := fun _ => some (none)

theorem decideClub (x : Overhead.Organization) :
   some (memberCosts x) = (branchesClub).assigned x := by
   simp [LocalCases.Branches.assigned,branchesClub,memberCosts,Overhead.capped];grind

def branchesAssociation : LocalCases.Branches (Patron.Entity) (Bool × Bool × Bool) where
   subject := fun x => x.cooperativeCorporation || x.farm521
   overrideRule := fun x => !x.farm521 && (x.otherExempt || x.mutualSavingsOrInsurance || x.ruralElectricOrTelephone)
   elsewhere := fun x => some ((false,false,x.ruralElectricOrTelephone))
   normal := fun x => some ((true,x.farm521,x.ruralElectricOrTelephone))
   exceptional := fun x => some ((false,false,x.ruralElectricOrTelephone))

theorem decideAssociation (x : Patron.Entity) :
   some (cooperativeUse x) = (branchesAssociation).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAssociation,cooperativeUse,Patron.federal];grind

def branchesBuildingLoan : LocalCases.Branches (MutualShare) (Nat) where
   subject := fun x => x.mutualOrganizationAndOperationAtLeastInPart && (x.buildingAndLoan || x.federalSavingsAndLoan)
   overrideRule := fun x => !x.withdrawable
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.paidCreditedOrApportioned)
   exceptional := fun _ => some (0)

theorem decideBuildingLoan (x : MutualShare) :
   some (shareReturn x) = (branchesBuildingLoan).assigned x := by
   simp [LocalCases.Branches.assigned,branchesBuildingLoan,shareReturn];grind

def branchesCoopNet : LocalCases.Branches (Int × Nat × Nat) (Int) where
   subject := fun x => x.2.2≤x.2.1
   overrideRule := fun x => 0<x.2.2
   elsewhere := fun _ => none
   normal := fun x => some (x.1-x.2.1)
   exceptional := fun x => some (x.1+x.2.2-x.2.1)

theorem decideCoopNet (x : Int × Nat × Nat) :
   cooperativeNet x = (branchesCoopNet).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCoopNet,cooperativeNet];grind

def branchesFarm : LocalCases.Branches (Producer) (Nat) where
   subject := fun x => x.allocated.valid && decide (producing x)
   overrideRule := fun x => decide (earnedAllocation x)
   elsewhere := fun x => if x.allocated.valid then some 0 else none
   normal := fun x => some (x.activeMemberAndNonprofitNonmemberIncome)
   exceptional := fun x => some (x.activeMemberAndNonprofitNonmemberIncome+x.membersAllocatedOutsideThatIncome)

theorem decideFarm (x : Producer) :
   farmDistribution x = (branchesFarm).assigned x := by
   cases h : x.allocated.valid
   · simp [LocalCases.Branches.assigned,branchesFarm,h,farmDistribution]
   · by_cases k : producing x <;> by_cases w : earnedAllocation x <;>
       simp [LocalCases.Branches.assigned,branchesFarm,h,k,w,marketing_or_procurement]

def branchesMemberIncome : LocalCases.Branches (OtherMutual) (Nat) where
   subject := fun x => x.otherAssociationOrganizedOperatingAsCooperativeOrMutual && !consumerMarket x.products
   overrideRule := fun x => decide (creditedSavings x)
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.businessWithMembers+x.nonprofitBusinessWithOthers+x.memberCreditUnionReciprocalIncome)
   exceptional := fun x => some (x.businessWithMembers+x.nonprofitBusinessWithOthers+x.memberCreditUnionReciprocalIncome+x.additionalInvestmentIncome)

theorem decideMemberIncome (x : OtherMutual) :
   some (forMembers x) = (branchesMemberIncome).assigned x := by
   have h := (credit_union_and_sales x _).mp rfl
   simp [LocalCases.Branches.assigned,branchesMemberIncome];grind

def branchesDocumented (k : Bool) : LocalCases.Branches (Store) (LocalDistribution) where
   subject := fun x => x.allocated.valid && x.notified.valid && x.returnDueWithExtensions.valid
   overrideRule := fun x => k && x.gasProducer3001 && !x.certificationFiledAsPrescribed
   elsewhere := fun _ => none
   normal := fun x => some (⟨postedRefund k x,k && x.gasProducer3001,false,postedRefund k x⟩)
   exceptional := fun x => some (⟨postedRefund k x,true,true,0⟩)

theorem decideDocumented (k : Bool) (x : Store) :
   documentedRefund k x = (branchesDocumented k).assigned x := by
   by_cases ready : x.allocated.valid ∧ x.notified.valid ∧ x.returnDueWithExtensions.valid
   · have yes := (returns_for_patrons k x _).mpr ⟨ready.1,ready.2.1,ready.2.2,rfl⟩
     rw [yes]
     cases k <;> cases f : x.gasProducer3001 <;>
       simp [LocalCases.Branches.assigned,branchesDocumented,ready,postedRefund,prescribedRefund,refundAllowed,kindOfCoop,f] <;> grind
   · simp [LocalCases.Branches.assigned,branchesDocumented,documentedRefund,and_assoc,ready]

def branchesConversion (k : Bool) : LocalCases.Branches (IssuerRedemption) (Nat) where
   subject := fun x => modernTerms k x && x.paidOrIncurredByIssuerOfDebt && x.convertibleIssuerOr1563a1Group
   overrideRule := fun x => priorBinding x
   elsewhere := fun x => if modernTerms k x then some 0 else none
   normal := fun x => some (x.repurchasePrice-(issueAfterInterest k x+x.normalCall+x.establishedBorrowingOnly))
   exceptional := fun _ => some (0)

theorem decideConversion (k : Bool) (x : IssuerRedemption) :
   premiumBar k x = (branchesConversion k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesConversion,premiumBar,DRD.denied];grind

def branchesRides : LocalCases.Branches (SubsidyYear) (Nat) where
   subject := fun x => supportedWorker x.worker && x.eligiblePurposeOfBusinessAndPaymentYear && allowedTrip x.vehicle x.mode && x.facilityMonthsBefore≤x.facilityMonthsThrough
   overrideRule := fun x => isFacility x.mode
   elsewhere := fun x => if x.facilityMonthsBefore≤x.facilityMonthsThrough then some 0 else none
   normal := fun x => some (x.cost)
   exceptional := fun x => some (Research.recognized x.cost 36 x.facilityMonthsThrough-Research.recognized x.cost 36 x.facilityMonthsBefore)

theorem decideRides (x : SubsidyYear) :
   tripCost x = (branchesRides).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRides,tripCost,Expense.serviceExpense];grind
end TaxLaw.CompanyGroupLaw
