import TaxLaw.OwnershipExceptionCases
namespace TaxLaw.EntityIncomeLaw
open Lean
def branchesYearChoice (k : Bool) : LocalCases.Branches (ElectedYear) (Accounts.Conditions) where
   subject := fun x => ready444 x
   overrideRule := fun x => grandfather444 x
   elsewhere := fun _ => none
   normal := fun x => some (Accounts.conditions k x.facts)
   exceptional := fun x => some (⟨true,Accounts.deferral x.facts,!k && x.facts.entity != .services, x.facts.entity == .services⟩)

theorem decideYearChoice (k : Bool) (x : ElectedYear) :
   chosenYear k x = (branchesYearChoice k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesYearChoice,chosenYear] <;> grind

def branchesAllocate (k : Bool) : LocalCases.Branches (Accounts.Control) (Bool × Bool × Bool) where
   subject := fun x => Accounts.controlled x
   overrideRule := fun x => k && x.waterEdgeOverride
   elsewhere := fun _ => none
   normal := fun x => some (Accounts.allocation x)
   exceptional := fun _ => none

theorem decideAllocate (k : Bool) (x : Accounts.Control) :
   relatedAccounts k x = (branchesAllocate k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAllocate,relatedAccounts,allocationApplies] <;> grind

def branchesConversion : LocalCases.Branches (Accounts.Correction) (Int × Nat) where
   subject := fun x => x.differentMethod && x.regulatedPeriod>0
   overrideRule := fun x => x.taxpayerInitiated
   elsewhere := fun _ => none
   normal := fun x => some (x.omittedLessDuplicate,x.regulatedPeriod)
   exceptional := fun x => some (x.omittedLessDuplicate+x.preStatuteAmount,x.regulatedPeriod)

theorem decideConversion (x : Accounts.Correction) :
   correctiveAmounts true x = (branchesConversion).assigned x := by
   simp [LocalCases.Branches.assigned,branchesConversion,correctiveAmounts,Accounts.catchup] <;> grind

def branchesAdjustment : LocalCases.Branches (HistoricalAdjustment) (Int × Nat) where
   subject := fun x => x.electedLastPre1990 && x.compelledByAmendments && x.ordinaryPeriod>0
   overrideRule := fun x => x.ordinaryPeriod<2
   elsewhere := fun _ => none
   normal := fun x => some (x.netChapter13Adjustment-x.suspenseAtClose,2)
   exceptional := fun x => some (x.netChapter13Adjustment-x.suspenseAtClose,x.ordinaryPeriod)

theorem decideAdjustment (x : HistoricalAdjustment) :
   fromSuspense x = (branchesAdjustment).assigned x := by
   simp [LocalCases.Branches.assigned,branchesAdjustment,fromSuspense] <;> grind

def branchesFarmAccount : LocalCases.Branches (Accounts.Suspense) (Nat × Nat) where
   subject := fun x => suspenseEra x
   overrideRule := fun x => x.firstDate≤19970608
   elsewhere := fun _ => none
   normal := fun x => some (min (2*(x.balanceBefore-leftPeriods x*x.reducedOtherwise)) (leftPeriods x*incomeCapDoubled x),2*leftPeriods x)
   exceptional := fun x => some (0,2*leftPeriods x)

theorem decideFarmAccount (x : Accounts.Suspense) :
   farmSuspense x = (branchesFarmAccount).assigned x := by
   simp [LocalCases.Branches.assigned,branchesFarmAccount,farmSuspense] <;> grind

def branchesCardPriority : LocalCases.Branches (CardTiming) (Bool) where
   subject := fun x => x.normallySubjectTo451b
   overrideRule := fun x => specifiedFee x
   elsewhere := fun _ => some (false)
   normal := fun _ => some (true)
   exceptional := fun _ => some (false)

theorem decideCardPriority (x : CardTiming) :
   some (afsPriority true x) = (branchesCardPriority).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCardPriority,afsPriority] <;> grind

def branchesWeatherTiming (k : Bool) : LocalCases.Branches (TimingElection) (Bool × Nat) where
   subject := fun x => weatherEligible x
   overrideRule := fun x => replacementElection k x
   elsewhere := fun _ => some (false,0)
   normal := fun x => some (x.regularElection,if x.regularElection then x.incomeFromExcess else 0)
   exceptional := fun x => some (true,x.incomeFromExcess)

theorem decideWeatherTiming (k : Bool) (x : TimingElection) :
   some (cattleIncome k x) = (branchesWeatherTiming k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesWeatherTiming,cattleIncome] <;> grind

def branchesInitial : LocalCases.Branches (FirstYear) (Nat) where
   subject := fun x => firstYearValid x
   overrideRule := fun x => !Accounts.qualifies x.kind
   elsewhere := fun _ => none
   normal := fun x => some (x.sale.annualRecapture+Accounts.paidGain x.sale (x.principalBeyondDebt+Accounts.assumedPayment x.sale))
   exceptional := fun x => some (x.sale.annualRecapture+Accounts.profit x.sale)

theorem decideInitial (x : FirstYear) :
   installmentYear x = (branchesInitial).assigned x := by
   simp [LocalCases.Branches.assigned,branchesInitial,installmentYear,Accounts.firstHit] <;> grind

def branchesInterestDue (k : Bool) : LocalCases.Branches (DeferredSale) (Nat) where
   subject := fun x => x.saleAndNoteAggregationConfirmed
   overrideRule := fun x => !interestApplies x
   elsewhere := fun _ => none
   normal := fun x => some (Accounts.surcharge x.obligation (saleRate k x) x.closingInterestBP)
   exceptional := fun _ => some (0)

theorem decideInterestDue (k : Bool) (x : DeferredSale) :
   deferredCharge k x = (branchesInterestDue k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesInterestDue,deferredCharge,interestApplies,Accounts.surcharge] <;> grind

def branchesCondemned : LocalCases.Branches (CompensationContract) (Bool × Bool) where
   subject := fun x => x.disposedByRequisitionOrCondemnation && x.paymentSatisfies24667
   overrideRule := fun x => !(x.contractConforms1263_015 || x.contractConforms15854_1)
   elsewhere := fun _ => some (false,false)
   normal := fun x => some (true,x.taxpayerElects24667)
   exceptional := fun _ => some (false,false)

theorem decideCondemned (x : CompensationContract) :
   some (condemnationChoice x) = (branchesCondemned).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCondemned,condemnationChoice] <;> grind

def branchesExitState : LocalCases.Branches (Accounts.Depart) (OnDeparture) where
   subject := fun x => remainingReport x
   overrideRule := fun x => Accounts.skips x
   elsewhere := fun _ => some (.noAcceleration)
   normal := fun x => some (.include x.lastTaxYear x.notYetReported x.cessationDay)
   exceptional := fun _ => some (.noAcceleration)

theorem decideExitState (x : Accounts.Depart) :
   some (exiting x) = (branchesExitState).assigned x := by
   simp [LocalCases.Branches.assigned,branchesExitState,exiting] <;> grind

def branchesMine : LocalCases.Branches (Accounts.Reserve) (Nat × Nat × Nat) where
   subject := fun x => x.electedQualifiedAssetsAndPortion
   overrideRule := fun x => x.completionRevocationDisposal
   elsewhere := fun _ => none
   normal := fun x => some (Accounts.reserveAmounts x)
   exceptional := fun _ => none

theorem decideMine (x : Accounts.Reserve) :
   mine x = (branchesMine).assigned x := by
   simp [LocalCases.Branches.assigned,branchesMine,mine] <;> grind

def branchesShortBond : LocalCases.Branches (ShortBond) (Nat) where
   subject := fun x => shortDiscountRule x
   overrideRule := fun x => x.paidAtMaturitySoldOrDisposed
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.originalDiscount)
   exceptional := fun _ => some (0)

theorem decideShortBond (x : ShortBond) :
   some (withheldDiscount x) = (branchesShortBond).assigned x := by
   simp [LocalCases.Branches.assigned,branchesShortBond,withheldDiscount] <;> grind

def branchesPrepaid (k : Bool) : LocalCases.Branches (DeferredSubscription) (Nat) where
   subject := fun x => Accounts.validAdvance false (subscriptionTerms k false x)
   overrideRule := fun x => Accounts.flushBalance k (subscriptionTerms k false x)
   elsewhere := fun _ => none
   normal := fun x => some ((subscriptionTerms k false x).allocableNow)
   exceptional := fun x => some ((subscriptionTerms k false x).previouslyUnreported)

theorem decidePrepaid (k : Bool) (x : DeferredSubscription) :
   advanceIncome k false x = (branchesPrepaid k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPrepaid,advanceIncome,Accounts.revenue] <;> grind

def branchesPastDues : LocalCases.Branches (PastDues) (Nat × Nat) where
   subject := fun x => x.offsetFromAdditionalInclusion<5
   overrideRule := fun x => x.offsetFromAdditionalInclusion==0
   elsewhere := fun _ => some (0,0)
   normal := fun x => some (0,min x.wouldHaveIncludedFromPriorThree x.alreadyIncludedInPriorThree)
   exceptional := fun x => some (x.wouldHaveIncludedFromPriorThree,min x.wouldHaveIncludedFromPriorThree x.alreadyIncludedInPriorThree)

theorem decidePastDues (x : PastDues) :
   some (duesAdjustment x) = (branchesPastDues).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPastDues,duesAdjustment] <;> grind

def branchesPriceChange : LocalCases.Branches (Accounts.Copy) (Nat) where
   subject := fun x => reviewedCopy x
   overrideRule := fun x => !Accounts.qualified x
   elsewhere := fun _ => none
   normal := fun x => some (min x.contractual x.adjustedForFailure)
   exceptional := fun _ => some (0)

theorem decidePriceChange (x : Accounts.Copy) :
   saleAdjustment x = (branchesPriceChange).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPriceChange,saleAdjustment,Accounts.excluded] <;> grind

def branchesReconstruct (k : Nat) : LocalCases.Branches (Accounts.Litigation) (Nat) where
   subject := fun x => awardSchedule k x
   overrideRule := fun x => !Accounts.eligibleClaim x.facts
   elsewhere := fun _ => none
   normal := fun x => some (min x.currentAttributableTax (x.prior.map Accounts.AnnualIncrease.attributableIncrease).sum)
   exceptional := fun x => some (x.currentAttributableTax)

theorem decideReconstruct (k : Nat) (x : Accounts.Litigation) :
   reconstructedTax k x = (branchesReconstruct k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesReconstruct,reconstructedTax,Accounts.capAward] <;> grind

def branchesMonth : LocalCases.Branches (Nat × Nat) (Nat) where
   subject := fun x => x.1<x.2
   overrideRule := fun x => 2*x.1>x.2
   elsewhere := fun _ => none
   normal := fun _ => some (0)
   exceptional := fun _ => some (1)

theorem decideMonth (x : Nat × Nat) :
   extraMonth x = (branchesMonth).assigned x := by
   simp [LocalCases.Branches.assigned,branchesMonth,extraMonth,Accounts.counted] <;> grind
end TaxLaw.EntityIncomeLaw
