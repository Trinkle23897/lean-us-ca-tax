import TaxLaw.AccruedIncomeExceptions
namespace TaxLaw.EntityIncomeLaw
open Lean
def branchesDiversify (k : Bool) : LocalCases.Branches (Funds.Portfolio) (Nat) where
   subject := fun x => Funds.checkQuarter x
   overrideRule := fun x => assetFailureWithRelief x
   elsewhere := fun _ => none
   normal := fun _ => some (0)
   exceptional := fun x => some (max (if k then 12500 else 50000) (Funds.regular k x.cure.netIncomeDuringFailure))

theorem decideDiversify (k : Bool) (x : Funds.Portfolio) :
   failureTax k x = (branchesDiversify k).assigned x := by
   have h := substantial_failure x
   simp [LocalCases.Branches.assigned,branchesDiversify,failureTax,Funds.assetLevy];grind

def branchesPostYear (k : Bool) : LocalCases.Branches (Funds.Spill) (Nat × Nat) where
   subject := fun x => Funds.validSpill x
   overrideRule := fun x => x.deemedDecemberOnRecordDateRule
   elsewhere := fun _ => none
   normal := fun x => some ((if Funds.inTime k x then x.specifiedOnReturn else 0),2026)
   exceptional := fun x => some (x.eligiblePaid,2025)

theorem decidePostYear (k : Bool) (x : Funds.Spill) :
   postYear k x = (branchesPostYear k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPostYear,postYear,Funds.attributes,Funds.previousYear] <;> grind

def branchesPassOn (k : Bool) : LocalCases.Branches (Funds.PassThrough) (Nat × Nat) where
   subject := fun x => x.closingAssets>0 && x.foreignSecuritiesClosing ≤ x.closingAssets && x.distributionEligible852a && x.elected
   overrideRule := fun x => if k then !(2*x.foreignSecuritiesClosing>x.closingAssets || x.qualifiedFundOfFunds) else !x.ownsEligibleCreditBond
   elsewhere := fun _ => none
   normal := fun x => some (x.totalPassable,Funds.assigned x)
   exceptional := fun _ => none

theorem decidePassOn (k : Bool) (x : Funds.PassThrough) :
   fundPassthrough k x = (branchesPassOn k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesPassOn,fundPassthrough,Funds.qualifiesElection] <;> grind

def branchesReported : LocalCases.Branches (Funds.Dividend) (Nat × Nat) where
   subject := fun x => x.adjustedGross>0
   overrideRule := fun x => x.gainDividend
   elsewhere := fun _ => none
   normal := fun x => some (min x.total x.eligibleReported243, if 100*x.qualifiedDividendsReceived < 95*x.adjustedGross then min x.total x.qualifiedReported else x.total)
   exceptional := fun _ => some (0,0)

theorem decideReported (x : Funds.Dividend) :
   ownerLimits x = (branchesReported).assigned x := by
   simp [LocalCases.Branches.assigned,branchesReported,ownerLimits,Funds.eligible] <;> grind

def branchesCalendar : LocalCases.Branches (Funds.Period) (Bool × Bool) where
   subject := fun x => x.usesCalendarYear || x.reitOnOrBefore19761004
   overrideRule := fun x => !x.usesCalendarYear
   elsewhere := fun _ => some (false,false)
   normal := fun x => some (true,x.changingPeriod && x.noActiveBusinessChangeForElection)
   exceptional := fun x => some (!x.changingPeriod,false)

theorem decideCalendar (x : Funds.Period) :
   some (Funds.calendar x) = (branchesCalendar).assigned x := by
   simp [LocalCases.Branches.assigned,branchesCalendar,Funds.calendar] <;> grind

def branchesElectionStatus : LocalCases.Branches (TrustElection) (LocalTreatment) where
   subject := fun x => linked x
   overrideRule := fun x => x.yearBeginning<2005
   elsewhere := fun x => some (⟨x.recognizedFederally,none,x.yearBeginning≥2005⟩)
   normal := fun x => some (⟨x.recognizedFederally,some x.federalAction,true⟩)
   exceptional := fun x => some (⟨x.recognizedFederally,some x.federalAction,false⟩)

theorem decideElectionStatus (x : TrustElection) :
   some (trustAction x) = (branchesElectionStatus).assigned x := by
   simp [LocalCases.Branches.assigned,branchesElectionStatus,trustAction] <;> grind

def branchesForeclosure : LocalCases.Branches (Funds.Foreclosed) (Distress) where
   subject := fun x => x.electedFederal || x.revoked
   overrideRule := fun x => x.revoked
   elsewhere := fun _ => some (.unavailableWithoutFederalElection)
   normal := fun x => some (if x.propertyAcquisitionAndGraceConditions then Distress.federalElectionBinds else .propertyOutsideGraceOrOtherConditions)
   exceptional := fun _ => some (.revokedNoSubsequentStateElection)

theorem decideForeclosure (x : Funds.Foreclosed) :
   some (seizedAsset x) = (branchesForeclosure).assigned x := by
   simp [LocalCases.Branches.assigned,branchesForeclosure,seizedAsset,Funds.eligibleForeclosure] <;> grind

def branchesServices : LocalCases.Branches (TenantService) (Nat) where
   subject := fun x => !exemptService false x
   overrideRule := fun x => serviceFloor x>2*x.allPropertyAmountsForPercentage
   elsewhere := fun _ => some (0)
   normal := fun x => some (if serviceFloor x*100>2*x.allPropertyAmountsForPercentage then 2*x.allPropertyAmountsForPercentage else serviceFloor x)
   exceptional := fun _ => none

theorem decideServices (x : TenantService) :
   disallowedRents false x = (branchesServices).assigned x := by
   simp [LocalCases.Branches.assigned,branchesServices,disallowedRents] <;> grind

def branchesStatePenalty : LocalCases.Branches (FederalPenalties) (Nat) where
   subject := fun x => x.yearStart.valid && x.yearStart.stamp≥19980101
   overrideRule := fun x => x.acceptedCauseOwnership || x.acceptedCauseAction
   elsewhere := fun x => if x.yearStart.valid && x.yearStart.stamp≤19970805 then some 0 else none
   normal := fun x => some (x.imposedForOwnershipFailure+x.imposedForFailureToAct)
   exceptional := fun x => some ((if x.acceptedCauseOwnership then 0 else x.imposedForOwnershipFailure)+(if x.acceptedCauseAction then 0 else x.imposedForFailureToAct))

theorem decideStatePenalty (x : FederalPenalties) :
   matchingPenalty x = (branchesStatePenalty).assigned x := by
   simp [LocalCases.Branches.assigned,branchesStatePenalty,matchingPenalty] <;> grind

def branchesTrustCharge (k : Bool) : LocalCases.Branches (Funds.LeaseReturn) (Funds.PropertyTax) where
   subject := fun x => Funds.saleReturnValid x
   overrideRule := fun x => !Funds.meetsTrust x
   elsewhere := fun _ => none
   normal := fun x => some (Funds.reitBill k x)
   exceptional := fun _ => none

theorem decideTrustCharge (k : Bool) (x : Funds.LeaseReturn) :
   taxOnRealty k x = (branchesTrustCharge k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesTrustCharge,taxOnRealty] <;> grind

def branchesMinimumTax (k : Bool) : LocalCases.Branches (FranchiseMinimum) (FranchiseEffect) where
   subject := fun x => assetVehicle k x.entity
   overrideRule := fun x => x.otherwisePayable23153 == 0
   elsewhere := fun _ => some (.outside)
   normal := fun x => some (.remit23153 x.otherwisePayable23153 k)
   exceptional := fun _ => some (.remit23153 0 k)

theorem decideMinimumTax (k : Bool) (x : FranchiseMinimum) :
   some (securitizationCharge k x) = (branchesMinimumTax k).assigned x := by
   simp [LocalCases.Branches.assigned,branchesMinimumTax,securitizationCharge] <;> grind

def branchesLateCash : LocalCases.Branches (Funds.Funding) (Nat) where
   subject := fun x => x.afterStartup
   overrideRule := fun x => x.cash && (x.qualifiedCleanUpOrLiquidation || x.guarantee || x.withinThreeMonths || x.residualHolderQualifiedReserveOrOtherAllowed)
   elsewhere := fun _ => some (0)
   normal := fun x => some (x.value)
   exceptional := fun _ => some (0)

theorem decideLateCash (x : Funds.Funding) :
   some (Funds.postStartup x) = (branchesLateCash).assigned x := by
   simp [LocalCases.Branches.assigned,branchesLateCash,Funds.postStartup] <;> grind

def branchesRetainOld : LocalCases.Branches (Funds.Amendment) (Bool) where
   subject := fun x => x != .remainder
   overrideRule := fun x => x == .inflationActAMTreference
   elsewhere := fun _ => some (false)
   normal := fun x => some (x == .conformingCAREScrossReference)
   exceptional := fun _ => some (true)

theorem decideRetainOld (x : Funds.Amendment) :
   some (retainedReference x) = (branchesRetainOld).assigned x := by
   cases x <;> decide +kernel

def branchesExcess : LocalCases.Branches (ExcessIncome) (Nat × Nat × Nat) where
   subject := fun x => x.totalOfExcessInclusions>0
   overrideRule := fun x => x.subjectTo511
   elsewhere := fun x => some (x.incomeBeforeFloor,x.amtiBeforeFloor,0)
   normal := fun x => some (max x.incomeBeforeFloor x.totalOfExcessInclusions, max x.amtiBeforeFloor x.totalOfExcessInclusions,0)
   exceptional := fun x => some (max x.incomeBeforeFloor x.totalOfExcessInclusions, max x.amtiBeforeFloor x.totalOfExcessInclusions,x.totalOfExcessInclusions)

theorem decideExcess (x : ExcessIncome) :
   some (residualFloor x) = (branchesExcess).assigned x := by
   simp [LocalCases.Branches.assigned,branchesExcess,residualFloor,Funds.floorInclusions] <;> grind

def branchesRegularNote : LocalCases.Branches (Funds.Regular) (Nat × Nat) where
   subject := fun x => x.dispositionGain>0
   overrideRule := fun x => x.yield110AFRSinceAcquisition≤x.incomeActuallyIncludibleSinceAcquisition
   elsewhere := fun x => some (x.accrued,0)
   normal := fun x => some (x.accrued+Funds.converted x,x.dispositionGain-Funds.converted x)
   exceptional := fun x => some (x.accrued,x.dispositionGain)

theorem decideRegularNote (x : Funds.Regular) :
   some (Funds.onSale x) = (branchesRegularNote).assigned x := by
   simp [LocalCases.Branches.assigned,branchesRegularNote,Funds.onSale,Funds.ordinaryAccrued,Funds.converted] <;> grind

def branchesPoolSales : LocalCases.Branches (Funds.ConduitReturn) (Nat) where
   subject := fun x => x.allSpecialAmountsAndStatusConfirmed && Funds.recognized x.tests
   overrideRule := fun x => Funds.inLiquidation x.windup
   elsewhere := fun _ => none
   normal := fun x => some (Funds.subjectTo100 false x.proceeds)
   exceptional := fun x => some (Funds.subjectTo100 true x.proceeds)

theorem decidePoolSales (x : Funds.ConduitReturn) :
   prohibitedConduit x = (branchesPoolSales).assigned x := by
   by_cases h : Funds.recognized x.tests <;> cases t : Funds.inLiquidation x.windup <;>
      simp [LocalCases.Branches.assigned,branchesPoolSales,prohibitedConduit,Funds.conduitTax,h,t]
end TaxLaw.EntityIncomeLaw
